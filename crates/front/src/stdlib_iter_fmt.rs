use super::stdlib::{DropState, StrPat};
use super::{Lower, Place, V, ir_scalar};
use crate::ty::{K, Ty, Tys};
use crate::world::{DefKind, Encoding, NONE, Pass, Repr};
use crate::{Error, R};
use nanorust_ir::{
    BinaryOp, CastOp, Data, DataInit, FuncId, FunctionBuilder, IntCC, Linkage, MemFlags, Reloc, Signature, SymbolRef, Type, Value,
    Visibility,
};

struct PeekMutOffsets {
    heap: u64,
    original_len: u64,
    original_len_direct: bool,
    ptr: u64,
    len: u64,
    elem_ty: Ty,
}

struct ExtractOffsets {
    vec: u64,
    ptr: u64,
    len: u64,
    idx: u64,
    end: u64,
    del: u64,
    old_len: u64,
    pred: u64,
    pred_ty: Ty,
    elem: Ty,
}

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

#[derive(Clone, Copy)]
struct CollectBranch {
    success: u32,
    failure: u32,
    error_ty: Option<Ty>,
}

struct OptionMapOffsets {
    iter_off: u64,
    f_off: u64,
    iter_ty: Ty,
    f_ty: Ty,
    state: Option<(u64, Ty)>,
}

struct ChunkByOffsets {
    slice_off: u64,
    slice_ty: Ty,
    pred_off: u64,
    pred_ty: Ty,
}

struct FuseIterOffsets {
    iter_off: u64,
    opt_ty: Ty,
    inner_ty: Ty,
}

struct CycleIterOffsets {
    orig_off: u64,
    iter_off: u64,
    iter_ty: Ty,
}

pub(super) struct OnceIterOffsets {
    pub(super) inner_off: u64,
    pub(super) inner_ty: Ty,
    pub(super) elem_ty: Ty,
}

pub(super) struct FilterIterOffsets {
    pub(super) iter_off: u64,
    pub(super) pred_off: u64,
    pub(super) iter_ty: Ty,
    pub(super) pred_ty: Ty,
}

pub(super) struct TakeIterOffsets {
    pub(super) iter_off: u64,
    pub(super) n_off: u64,
    pub(super) iter_ty: Ty,
}

pub(super) struct CopiedIterOffsets {
    pub(super) it_off: u64,
    pub(super) it_ty: Ty,
    pub(super) elem_ty: Ty,
}

pub(super) struct ClonedIterOffsets {
    pub(super) it_off: u64,
    pub(super) it_ty: Ty,
    pub(super) elem_ty: Ty,
}

pub(super) struct StrSplitStrIterOffsets {
    pub(super) start_off: u64,
    pub(super) end_off: u64,
    pub(super) allow_trailing_off: u64,
    pub(super) finished_off: u64,
    pub(super) haystack_off: u64,
    pub(super) needle_off: u64,
    pub(super) inclusive: bool,
    pub(super) reverse: bool,
}

pub(super) struct StrSplitCharArrIterOffsets {
    pub(super) start_off: u64,
    pub(super) end_off: u64,
    pub(super) allow_trailing_off: u64,
    pub(super) finished_off: u64,
    pub(super) haystack_off: u64,
    pub(super) char_eq_off: u64,
    pub(super) arr_len: u64,
    pub(super) inclusive: bool,
}

pub(super) struct StepByIterOffsets {
    pub(super) iter_off: u64,
    pub(super) iter_ty: Ty,
    pub(super) step_minus_one_off: u64,
    pub(super) first_take_off: u64,
}

pub(super) struct StrSplitPredIterOffsets {
    count_off: Option<u64>,
    pub(super) start_off: u64,
    pub(super) end_off: u64,
    pub(super) allow_trailing_off: u64,
    pub(super) finished_off: u64,
    pub(super) haystack_off: u64,
    pub(super) pred_off: u64,
    pub(super) pred_ty: Ty,
    pub(super) inclusive: bool,
    pub(super) terminator: bool,
}

pub(super) struct StrSplitNCharIterOffsets {
    pub(super) sp: StrSplitCharIterOffsets,
    pub(super) count_off: u64,
}

pub(super) struct StrMatchIndicesIterOffsets {
    pub(super) haystack_off: u64,
    pub(super) needle_off: u64,
    pub(super) pos_off: u64,
}

pub(super) struct EscapeDefaultOffsets {
    item: Ty,
    pub(super) data_off: u64,
    pub(super) start_off: u64,
    pub(super) end_off: u64,
}

pub(super) struct StrBytesIterOffsets {
    pub(super) inner_off: u64,
    pub(super) inner_ty: Ty,
}

pub(super) struct StrSplitCharIterOffsets {
    pub(super) start_off: u64,
    pub(super) end_off: u64,
    pub(super) allow_trailing_off: u64,
    pub(super) finished_off: u64,
    pub(super) haystack_off: u64,
    pub(super) finger_off: u64,
    pub(super) finger_back_off: u64,
    pub(super) needle_off: u64,
    pub(super) utf8_size_off: u64,
    pub(super) utf8_encoded_off: u64,
}

pub(super) struct RepeatNIterOffsets {
    pub(super) inner_off: u64,
    pub(super) opt_ty: Ty,
    pub(super) inner_ty: Ty,
    pub(super) count_off: u64,
    pub(super) elem_off: u64,
    pub(super) elem_ty: Ty,
}

pub(super) struct PeekableIterOffsets {
    pub(super) iter_off: u64,
    pub(super) iter_ty: Ty,
    pub(super) peeked_off: u64,
    pub(super) peeked_ty: Ty,
    pub(super) inner_opt_ty: Ty,
    pub(super) item_ty: Ty,
}

pub(super) struct ChunksIterOffsets {
    pub(super) v_off: u64,
    pub(super) item_ty: Ty,
    pub(super) cs_off: u64,
    pub(super) elem_ty: Ty,
    pub(super) is_rev: bool,
}

pub(super) struct WindowsIterOffsets {
    pub(super) v_off: u64,
    pub(super) item_ty: Ty,
    pub(super) size_off: u64,
    pub(super) elem_ty: Ty,
}

pub(super) struct SpliceOffsets {
    pub(super) drain_off: u64,
    pub(super) drain_ty: Ty,
    pub(super) drain: DrainOffsets,
    pub(super) replace_off: u64,
    pub(super) replace_ty: Ty,
}

pub(super) struct CharsIterOffsets {
    pub(super) ptr_off: u64,
    pub(super) end_off: u64,
}

pub(super) struct SplitWhitespaceIterOffsets {
    pub(super) start_off: u64,
    pub(super) end_off: u64,
    pub(super) allow_trailing_off: u64,
    pub(super) finished_off: u64,
    pub(super) haystack_off: u64,
    pub(super) front_off: u64,
    pub(super) chars_ptr_off: u64,
    pub(super) chars_end_off: u64,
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
    fn peek_mut_offsets(&mut self, ty: Ty) -> R<Option<PeekMutOffsets>> {
        if self.world.tys.kind(ty) != K::Adt || !self.world.path_eq(self.world.tys.a(ty), "alloc::collections::binary_heap::PeekMut") {
            return Ok(None);
        }
        let Some((heap, heap_ref)) = self.adt_field_by_name(ty, "heap")? else {
            return Ok(None);
        };
        let Some((original_len, original_ty)) = self.adt_field_by_name(ty, "original_len")? else {
            return Ok(None);
        };
        if self.world.tys.kind(heap_ref) != K::RefMut || !self.is_option_ty(original_ty) {
            return Ok(None);
        }
        let len_layout = self.lay(original_ty)?;
        let direct_opt = match (len_layout.size, &len_layout.tag) {
            (8, Some((_, 0, Encoding::Niche { start: 0, .. }))) => false,
            (16, Some((_, 0, Encoding::Direct))) => true,
            _ => return Ok(None),
        };
        let heap_ty = self.world.tys.inner(heap_ref);
        let Some((data, vec_ty)) = self.adt_field_by_name(heap_ty, "data")? else {
            return Ok(None);
        };
        let Some((ptr, _, len, elem_ty)) = self.vec_field_offsets(vec_ty)? else {
            return Ok(None);
        };
        Ok(Some(PeekMutOffsets {
            heap,
            original_len,
            original_len_direct: direct_opt,
            ptr: data + ptr,
            len: data + len,
            elem_ty,
        }))
    }

    pub(super) fn try_deref_heap_guard(&mut self, addr: Value, ty: Ty, target: Ty, mutable: bool) -> R<Option<V>> {
        let Some(offsets) = self.peek_mut_offsets(ty)? else {
            return Ok(None);
        };
        if target != offsets.elem_ty {
            return Ok(None);
        }
        let heap = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, offsets.heap as i32);
        if mutable {
            let len = self.b.load(Type::I64, MemFlags::aligned(8), heap, offsets.len as i32);
            let one = self.b.iconst(Type::I64, 1);
            let preserve = self.b.icmp(IntCC::Ugt, len, one);
            let shorten = self.b.create_block();
            let ready = self.b.create_block();
            self.b.brif(preserve, shorten, &[], ready, &[]);
            self.b.switch_to_block(shorten);
            if offsets.original_len_direct {
                let tag_some = self.b.iconst(Type::I8, 0);
                self.b.store(MemFlags::aligned(1), tag_some, addr, offsets.original_len as i32);
                self.b.store(MemFlags::aligned(8), len, addr, (offsets.original_len + 8) as i32);
            } else {
                self.b.store(MemFlags::aligned(8), len, addr, offsets.original_len as i32);
            }
            self.b.store(MemFlags::aligned(8), one, heap, offsets.len as i32);
            self.b.jump(ready, &[]);
            self.b.switch_to_block(ready);
        }
        Ok(Some(V::Scalar(self.b.load(
            Type::Ptr,
            MemFlags::aligned(8),
            heap,
            offsets.ptr as i32,
        ))))
    }

    pub(super) fn try_drop_heap_guard(&mut self, addr: Value, ty: Ty) -> R<bool> {
        let Some(offsets) = self.peek_mut_offsets(ty)? else {
            return Ok(false);
        };
        let (len, changed) = if offsets.original_len_direct {
            let tag = self.b.load(Type::I8, MemFlags::aligned(1), addr, offsets.original_len as i32);
            let zero8 = self.b.iconst(Type::I8, 0);
            let is_some = self.b.icmp(IntCC::Eq, tag, zero8);
            let val = self
                .b
                .load(Type::I64, MemFlags::aligned(8), addr, (offsets.original_len + 8) as i32);
            (val, is_some)
        } else {
            let val = self.b.load(Type::I64, MemFlags::aligned(8), addr, offsets.original_len as i32);
            let zero = self.b.iconst(Type::I64, 0);
            (val, self.b.icmp(IntCC::Ne, val, zero))
        };
        let restore = self.b.create_block();
        let done = self.b.create_block();
        self.b.brif(changed, restore, &[], done, &[]);
        self.b.switch_to_block(restore);
        let heap = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, offsets.heap as i32);
        self.b.store(MemFlags::aligned(8), len, heap, offsets.len as i32);
        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), heap, offsets.ptr as i32);
        self.sift_heap_root(ptr, len, offsets.elem_ty, NONE)?;
        self.b.jump(done, &[]);
        self.b.switch_to_block(done);
        Ok(true)
    }

    fn sift_heap_root(&mut self, buf: Value, new_len: Value, elem_ty: Ty, expr: u32) -> R<()> {
        let elem_lay = self.lay(elem_ty)?;
        if elem_lay.size == 0 {
            return Ok(());
        }
        let ord_def = self
            .world
            .path_def("core::cmp::Ordering")
            .ok_or(Error::Unsupported("Ordering", expr))?;
        let less_v = self
            .adt_variant_by_name(ord_def, "Less")
            .ok_or(Error::Unsupported("Ordering::Less", expr))?;
        let ord_ty = self.world.tys.adt(ord_def, &[]);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
        let sift_hdr = self.b.create_block();
        let sift_chk_r = self.b.create_block();
        let sift_cmp_r = self.b.create_block();
        let sift_set_r = self.b.create_block();
        let sift_cmp_p = self.b.create_block();
        let sift_swap = self.b.create_block();
        let sift_done = self.b.create_block();
        let tmp_slot = self.slot(elem_lay.size, elem_lay.align)?;
        let pos_var = self.b.declare_var(Type::I64);
        let child_var = self.b.declare_var(Type::I64);
        self.b.def_var(pos_var, zero64);
        self.b.jump(sift_hdr, &[]);
        self.b.switch_to_block(sift_hdr);
        let pos = self.b.use_var(pos_var);
        let two_pos = self.b.binary(BinaryOp::Iadd, pos, pos);
        let left = self.b.binary(BinaryOp::Iadd, two_pos, one64);
        let has_left = self.b.icmp(IntCC::Ult, left, new_len);
        self.b.brif(has_left, sift_chk_r, &[], sift_done, &[]);
        self.b.switch_to_block(sift_chk_r);
        self.b.def_var(child_var, left);
        let right = self.b.binary(BinaryOp::Iadd, left, one64);
        let has_right = self.b.icmp(IntCC::Ult, right, new_len);
        self.b.brif(has_right, sift_cmp_r, &[], sift_cmp_p, &[]);
        self.b.switch_to_block(sift_cmp_r);
        let l_off_b = self.b.binary(BinaryOp::Imul, left, es);
        let l_off = self.b.cast(CastOp::Bitcast, Type::Ptr, l_off_b);
        let r_off_b = self.b.binary(BinaryOp::Imul, right, es);
        let r_off = self.b.cast(CastOp::Bitcast, Type::Ptr, r_off_b);
        let l_ptr = self.b.binary(BinaryOp::Iadd, buf, l_off);
        let r_ptr = self.b.binary(BinaryOp::Iadd, buf, r_off);
        let lr_cv = self.emit_value_cmp(Place::Mem(l_ptr, None), Place::Mem(r_ptr, None), elem_ty, ord_ty, expr)?;
        let lr_cp = self.spill(lr_cv, ord_ty)?;
        let l_lt_r = self
            .variant_test(lr_cp, ord_ty, less_v)?
            .ok_or(crate::Error::Unsupported("Ordering::Less", expr))?;
        self.b.brif(l_lt_r, sift_set_r, &[], sift_cmp_p, &[]);
        self.b.switch_to_block(sift_set_r);
        self.b.def_var(child_var, right);
        self.b.jump(sift_cmp_p, &[]);
        self.b.switch_to_block(sift_cmp_p);
        let child = self.b.use_var(child_var);
        let p_off_b = self.b.binary(BinaryOp::Imul, pos, es);
        let p_off = self.b.cast(CastOp::Bitcast, Type::Ptr, p_off_b);
        let c_off_b = self.b.binary(BinaryOp::Imul, child, es);
        let c_off = self.b.cast(CastOp::Bitcast, Type::Ptr, c_off_b);
        let p_ptr = self.b.binary(BinaryOp::Iadd, buf, p_off);
        let c_ptr = self.b.binary(BinaryOp::Iadd, buf, c_off);
        let pc_cv = self.emit_value_cmp(Place::Mem(p_ptr, None), Place::Mem(c_ptr, None), elem_ty, ord_ty, expr)?;
        let pc_cp = self.spill(pc_cv, ord_ty)?;
        let p_lt_c = self
            .variant_test(pc_cp, ord_ty, less_v)?
            .ok_or(crate::Error::Unsupported("Ordering::Less", expr))?;
        self.b.brif(p_lt_c, sift_swap, &[], sift_done, &[]);
        self.b.switch_to_block(sift_swap);
        self.b.memcpy(tmp_slot, p_ptr, es);
        self.b.memcpy(p_ptr, c_ptr, es);
        self.b.memcpy(c_ptr, tmp_slot, es);
        self.b.def_var(pos_var, child);
        self.b.jump(sift_hdr, &[]);
        self.b.switch_to_block(sift_done);
        Ok(())
    }

    fn extract_offsets(&mut self, ty: Ty) -> R<Option<ExtractOffsets>> {
        if self.world.tys.kind(ty) != K::Adt || !self.world.path_eq(self.world.tys.a(ty), "alloc::vec::extract_if::ExtractIf") {
            return Ok(None);
        }
        let (Some((vec, borrow)), Some((idx, _)), Some((end, _)), Some((del, _)), Some((old_len, _)), Some((pred, pred_ty))) = (
            self.adt_field_by_name(ty, "vec")?,
            self.adt_field_by_name(ty, "idx")?,
            self.adt_field_by_name(ty, "end")?,
            self.adt_field_by_name(ty, "del")?,
            self.adt_field_by_name(ty, "old_len")?,
            self.adt_field_by_name(ty, "pred")?,
        ) else {
            return Ok(None);
        };
        let Some((ptr, _, len, elem)) = self.vec_field_offsets(self.world.tys.inner(borrow))? else {
            return Ok(None);
        };
        Ok(Some(ExtractOffsets {
            vec,
            ptr,
            len,
            idx,
            end,
            del,
            old_len,
            pred,
            pred_ty,
            elem,
        }))
    }

    #[inline(never)]
    fn start_extract(&mut self, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let [(receiver, borrow), (range, range_ty), (pred, pred_ty)] = *values else {
            return Ok(None);
        };
        let Some(d) = self.extract_offsets(ret_ty)? else {
            return Ok(None);
        };
        let addr = self.scalar(receiver, borrow)?;
        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, d.len as i32);
        let Some((start, end, valid)) = self.unpack_usize_range(range, range_ty, len, expr)? else {
            return Ok(None);
        };
        let ordered = self.b.icmp(IntCC::Ule, start, end);
        let fits = self.b.icmp(IntCC::Ule, end, len);
        let bounds = self.b.binary(BinaryOp::Band, ordered, fits);
        let valid = self.b.binary(BinaryOp::Band, bounds, valid);
        let init = self.b.create_block();
        let invalid = self.b.create_block();
        self.b.brif(valid, init, &[], invalid, &[]);
        self.b.switch_to_block(invalid);
        self.b.set_cold(invalid);
        self.emit_panic_msg(None, "extract_if range out of bounds", expr)?;
        self.b.switch_to_block(init);
        let layout = self.lay(ret_ty)?;
        let iter = self.slot(layout.size, layout.align)?;
        let zero = self.b.iconst(Type::I64, 0);
        self.b.store(MemFlags::aligned(8), zero, addr, d.len as i32);
        for (off, val) in [(d.vec, addr), (d.idx, start), (d.end, end), (d.del, zero), (d.old_len, len)] {
            self.b.store(MemFlags::aligned(8), val, iter, off as i32);
        }
        let target = self.ptr_add(iter, d.pred);
        self.store(Place::Mem(target, None), pred, pred_ty)?;
        self.canonical_owned(iter, ret_ty).map(Some)
    }

    #[inline(never)]
    fn extract_next(&mut self, addr: Value, d: ExtractOffsets, ret: Ty, variants: (u32, u32), expr: u32) -> R<V> {
        let vec = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, d.vec as i32);
        let data = self.b.load(Type::Ptr, MemFlags::aligned(8), vec, d.ptr as i32);
        let end = self.b.load(Type::I64, MemFlags::aligned(8), addr, d.end as i32);
        let pred = self.ptr_add(addr, d.pred);
        let size = self.lay(d.elem)?.size;
        let stride = self.b.iconst(Type::I64, size as u128);
        let one = self.b.iconst(Type::I64, 1);
        let test = self.b.create_block();
        let apply = self.b.create_block();
        let keep = self.b.create_block();
        let take = self.b.create_block();
        let empty = self.b.create_block();
        let done = self.b.create_block();
        let dest = self.dest(ret)?.ok_or(Error::Unsupported("extract_if result", expr))?;
        self.b.jump(test, &[]);
        self.b.switch_to_block(test);
        let index = self.b.load(Type::I64, MemFlags::aligned(8), addr, d.idx as i32);
        let more = self.b.icmp(IntCC::Ult, index, end);
        self.b.brif(more, apply, &[], empty, &[]);
        self.b.switch_to_block(apply);
        let item = self.indexed_addr(data, index, stride);
        let borrow = self.world.tys.reference(d.elem, true);
        let result = self.call_iter_fn(pred, d.pred_ty, &[(V::Scalar(item), borrow)], Tys::BOOL, expr)?;
        let remove = self.scalar(result, Tys::BOOL)?;
        let next = self.b.binary(BinaryOp::Iadd, index, one);
        self.b.store(MemFlags::aligned(8), next, addr, d.idx as i32);
        let deleted = self.b.load(Type::I64, MemFlags::aligned(8), addr, d.del as i32);
        self.b.brif(remove, take, &[], keep, &[]);
        self.b.switch_to_block(keep);
        let pos = self.b.binary(BinaryOp::Isub, index, deleted);
        let target = self.indexed_addr(data, pos, stride);
        self.b.memmove(target, item, stride);
        self.b.jump(test, &[]);
        self.b.switch_to_block(take);
        let count = self.b.binary(BinaryOp::Iadd, deleted, one);
        self.b.store(MemFlags::aligned(8), count, addr, d.del as i32);
        let value = self.read(Place::Mem(item, None), d.elem)?;
        let some = self.construct(ret, variants.0, &[value])?;
        self.store(dest, some, ret)?;
        self.b.jump(done, &[]);
        self.b.switch_to_block(empty);
        let none = self.construct(ret, variants.1, &[])?;
        self.store(dest, none, ret)?;
        self.b.jump(done, &[]);
        self.b.switch_to_block(done);
        self.read(dest, ret)
    }

    fn finish_extract(&mut self, addr: Value, d: ExtractOffsets, state: &mut DropState) -> R<()> {
        let vec = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, d.vec as i32);
        let data = self.b.load(Type::Ptr, MemFlags::aligned(8), vec, d.ptr as i32);
        let index = self.b.load(Type::I64, MemFlags::aligned(8), addr, d.idx as i32);
        let original = self.b.load(Type::I64, MemFlags::aligned(8), addr, d.old_len as i32);
        let deleted = self.b.load(Type::I64, MemFlags::aligned(8), addr, d.del as i32);
        let pos = self.b.binary(BinaryOp::Isub, index, deleted);
        let remaining = self.b.binary(BinaryOp::Isub, original, index);
        let size = self.lay(d.elem)?.size;
        let stride = self.b.iconst(Type::I64, size as u128);
        let src = self.indexed_addr(data, index, stride);
        let dst = self.indexed_addr(data, pos, stride);
        let bytes = self.b.binary(BinaryOp::Imul, remaining, stride);
        self.b.memmove(dst, src, bytes);
        let len = self.b.binary(BinaryOp::Isub, original, deleted);
        self.b.store(MemFlags::aligned(8), len, vec, d.len as i32);
        if self.needs_drop(d.pred_ty)? {
            let pred = self.ptr_add(addr, d.pred);
            state.depth += 1;
            self.drop_glue_depth(pred, d.pred_ty, state)?;
            state.depth -= 1;
        }
        Ok(())
    }

    pub(super) fn drain_iter_offsets(&mut self, ty: Ty) -> R<Option<DrainOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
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
        let p = self.world.path_small(adt);
        if p != "core::iter::adapters::map::Map" && p != "core::iter::Map" {
            return Ok(None);
        }
        self.iter_and_fn_offsets(ty)
    }

    pub(super) fn inspect_iter_offsets(&mut self, ty: Ty) -> R<Option<MapIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt || !self.world.path_eq(self.world.tys.a(ty), "core::iter::adapters::inspect::Inspect") {
            return Ok(None);
        }
        self.iter_and_fn_offsets(ty)
    }

    fn iter_and_fn_offsets(&mut self, ty: Ty) -> R<Option<MapIterOffsets>> {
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

    pub(super) fn empty_iter_item(&mut self, ty: Ty) -> Option<Ty> {
        if self.world.tys.kind(ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(ty)).as_str(),
                "core::iter::sources::empty::Empty" | "core::iter::Empty"
            )
        {
            return self.world.tys.args_of(ty).first().copied();
        }
        None
    }

    fn repeat_element(&mut self, ty: Ty) -> R<Option<(u64, Ty)>> {
        if self.world.tys.kind(ty) == K::Adt && self.world.path_small(self.world.tys.a(ty)) == "core::iter::sources::repeat::Repeat" {
            return self.adt_field_by_name(ty, "element");
        }
        Ok(None)
    }

    fn cycle_iter_offsets(&mut self, ty: Ty) -> R<Option<CycleIterOffsets>> {
        if self.world.tys.kind(ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(ty)).as_str(),
                "core::iter::adapters::cycle::Cycle" | "core::iter::Cycle"
            )
            && let Some((orig_off, orig_ty)) = self.adt_field_by_name(ty, "orig")?
            && let Some((iter_off, iter_ty)) = self.adt_field_by_name(ty, "iter")?
            && orig_ty == iter_ty
        {
            return Ok(Some(CycleIterOffsets {
                orig_off,
                iter_off,
                iter_ty,
            }));
        }
        Ok(None)
    }

    fn clone_cycle_source(&mut self, addr: Value, ty: Ty, expr: u32) -> R<V> {
        if self.empty_iter_item(ty).is_some() {
            return Ok(V::Zst);
        }
        if let Some(c) = self.copied_iter_offsets(ty)? {
            let inner = self.ptr_add(addr, c.it_off);
            let cloned = self.clone_cycle_source(inner, c.it_ty, expr)?;
            return self.construct(ty, NONE, &[cloned]);
        }
        let clone = self
            .world
            .lang_def("clone")
            .and_then(|t| self.world.trait_method(t, "clone"))
            .ok_or(Error::Unsupported("Cycle source Clone", expr))?;
        self.lower_clone_value(addr, ty, clone, expr)
    }

    pub(super) fn once_iter_offsets(&mut self, ty: Ty) -> R<Option<OnceIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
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

    pub(super) fn callable_unary_ret_ty(&mut self, f_ty: Ty) -> Option<Ty> {
        self.callable_ret_ty(f_ty, 1)
    }

    pub(super) fn callable_ret_ty(&mut self, mut f_ty: Ty, arity: usize) -> Option<Ty> {
        while self.world.tys.kind(f_ty).is_ref() {
            f_ty = self.world.tys.inner(f_ty);
        }
        match self.world.tys.kind(f_ty) {
            K::Dyn => {
                let (_, params, output) = self.world.dyn_fn_sig(self.world.tys.a(f_ty))?;
                (params.len() == arity).then_some(output)
            }
            K::Closure => {
                let id = self.world.tys.a(f_ty) as usize;
                if self.world.closures[id].params.len() == arity {
                    let cargs = self.world.tys.args_small(f_ty);
                    let raw_ret = self.world.subst_ty(self.world.closures[id].ret, &cargs);
                    Some(self.world.normalize_deep(raw_ret))
                } else {
                    None
                }
            }
            K::FnPtr => {
                let args = self.world.tys.args_of(f_ty);
                if args.len() == arity + 1 { Some(args[arity]) } else { None }
            }
            K::FnDef => {
                let fdef = self.world.tys.a(f_ty);
                let fargs = self.world.tys.args_small(f_ty);
                match self.world.def_kind[fdef as usize] {
                    DefKind::Fn | DefKind::AssocFn => {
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
                        if parts.len() == arity + 1 { Some(parts[arity]) } else { None }
                    }
                    DefKind::Variant => {
                        let adt_def = self.world.def_parent[fdef as usize];
                        self.world.load_adt(adt_def);
                        if self.world.def_fields[fdef as usize].len() == arity {
                            Some(self.world.tys.adt(adt_def, &fargs))
                        } else {
                            None
                        }
                    }
                    DefKind::Struct => {
                        self.world.load_adt(fdef);
                        if self.world.def_fields[fdef as usize].len() == arity {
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

    fn option_map_offsets(&mut self, ty: Ty) -> R<Option<OptionMapOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        let state = match p.as_str() {
            "core::iter::adapters::map_while::MapWhile" | "core::iter::MapWhile" => None,
            "core::iter::adapters::scan::Scan" | "core::iter::Scan" => {
                let Some(field) = self.adt_field_by_name(ty, "state")? else {
                    return Ok(None);
                };
                Some(field)
            }
            _ => return Ok(None),
        };
        let Some((iter_off, iter_ty)) = self.adt_field_by_name(ty, "iter")? else {
            return Ok(None);
        };
        let Some((f_off, f_ty)) = self.adt_field_by_name(ty, "predicate")?.or(self.adt_field_by_name(ty, "f")?) else {
            return Ok(None);
        };
        Ok(Some(OptionMapOffsets {
            state,
            iter_off,
            f_off,
            iter_ty,
            f_ty,
        }))
    }

    fn chunk_by_offsets(&mut self, ty: Ty) -> R<Option<ChunkByOffsets>> {
        if self.world.tys.kind(ty) != K::Adt || self.world.path_small(self.world.tys.a(ty)) != "core::slice::iter::ChunkBy" {
            return Ok(None);
        }
        let Some((slice_off, slice_ty)) = self.adt_field_by_name(ty, "slice")? else {
            return Ok(None);
        };
        let Some((pred_off, pred_ty)) = self.adt_field_by_name(ty, "predicate")? else {
            return Ok(None);
        };
        if self.world.tys.kind(slice_ty) != K::Ref
            || self.world.tys.kind(self.world.tys.inner(slice_ty)) != K::Slice
            || self.callable_ret_ty(pred_ty, 2) != Some(Tys::BOOL)
        {
            return Ok(None);
        }
        Ok(Some(ChunkByOffsets {
            slice_off,
            slice_ty,
            pred_off,
            pred_ty,
        }))
    }

    pub(super) fn call_iter_fn(&mut self, mut addr: Value, mut ty: Ty, args: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<V> {
        while self.world.tys.kind(ty).is_ref() && self.world.tys.kind(self.world.tys.inner(ty)) != K::Dyn {
            addr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
            ty = self.world.tys.inner(ty);
        }
        let place = Place::Mem(addr, None);
        if self.world.tys.kind(ty) == K::Closure {
            return self.call_closure_place(place, ty, args, expr);
        }
        let f = self.read(place, ty)?;
        self.call_callable_val(f, ty, args, ret_ty, expr)
    }

    fn emit_chunk_by(
        &mut self,
        iter_addr: Value,
        chunk: ChunkByOffsets,
        ret_ty: Ty,
        variants: (u32, u32),
        back: bool,
        expr: u32,
    ) -> R<Option<V>> {
        if self.world.tys.args_of(ret_ty) != [chunk.slice_ty] {
            return Ok(None);
        }
        let (some_v, none_v) = variants;
        let elem_ty = self.world.tys.inner(self.world.tys.inner(chunk.slice_ty));
        let elem_ref = self.world.tys.reference(elem_ty, false);
        let size = self.lay(elem_ty)?.size;
        let stride = self.b.iconst(Type::I64, size as u128);
        let slice = Place::Mem(self.ptr_add(iter_addr, chunk.slice_off), None);
        let pred = self.ptr_add(iter_addr, chunk.pred_off);
        let current = self.read(slice, chunk.slice_ty)?;
        let (ptr, len) = self.pair(current, chunk.slice_ty)?;
        let dest = self.dest(ret_ty)?;
        let empty = self.b.create_block();
        let scan = self.b.create_block();
        let compare = self.b.create_block();
        let emit = self.b.create_block();
        let done = self.b.create_block();
        let count = self.b.append_block_param(scan, Type::I64);
        let zero = self.b.iconst(Type::I64, 0);
        let one = self.b.iconst(Type::I64, 1);
        let exhausted = self.b.icmp(IntCC::Eq, len, zero);
        self.b.brif(exhausted, empty, &[], scan, &[one]);

        self.b.switch_to_block(empty);
        let none = self.construct(ret_ty, none_v, &[])?;
        if let Some(dst) = dest {
            self.store(dst, none, ret_ty)?;
        }
        self.b.jump(done, &[]);

        self.b.switch_to_block(scan);
        let rest = self.b.binary(BinaryOp::Isub, len, count);
        let split = if back { rest } else { count };
        let offset = self.b.binary(BinaryOp::Imul, split, stride);
        let bytes = self.b.cast(CastOp::Bitcast, Type::Ptr, offset);
        let right = self.b.binary(BinaryOp::Iadd, ptr, bytes);
        let more = self.b.icmp(IntCC::Ult, count, len);
        self.b.brif(more, compare, &[], emit, &[]);

        self.b.switch_to_block(compare);
        let step = self.b.cast(CastOp::Bitcast, Type::Ptr, stride);
        let left = self.b.binary(BinaryOp::Isub, right, step);
        let args = [(V::Scalar(left), elem_ref), (V::Scalar(right), elem_ref)];
        let matched = self.call_iter_fn(pred, chunk.pred_ty, &args, Tys::BOOL, expr)?;
        if !self.dead() {
            let keep = self.scalar(matched, Tys::BOOL)?;
            let next = self.b.binary(BinaryOp::Iadd, count, one);
            self.b.brif(keep, scan, &[next], emit, &[]);
        }

        self.b.switch_to_block(emit);
        let (head, tail) = if back { (right, ptr) } else { (ptr, right) };
        self.store(slice, V::Pair(tail, rest), chunk.slice_ty)?;
        let some = self.construct(ret_ty, some_v, &[V::Pair(head, count)])?;
        if let Some(dst) = dest {
            self.store(dst, some, ret_ty)?;
        }
        self.b.jump(done, &[]);
        self.b.switch_to_block(done);
        match dest {
            Some(dst) => self.read(dst, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    #[allow(clippy::type_complexity)]
    pub(super) fn slice_split_iter_offsets(&mut self, ty: Ty) -> R<Option<(u64, Ty, u64, Ty, u64, bool)>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        let (base, ty, inclusive) = match p.as_str() {
            "core::slice::iter::Split" => (0, ty, false),
            "core::slice::iter::SplitInclusive" => (0, ty, true),
            "core::slice::iter::RSplit" => {
                let Some((base, inner)) = self.adt_field_by_name(ty, "inner")? else {
                    return Ok(None);
                };
                if self.world.tys.kind(inner) != K::Adt || !self.world.path_eq(self.world.tys.a(inner), "core::slice::iter::Split") {
                    return Ok(None);
                }
                (base, inner, false)
            }
            _ => return Ok(None),
        };
        let Some((v_off, v_ty)) = self.adt_field_by_name(ty, "v")? else {
            return Ok(None);
        };
        let Some((pred_off, pred_ty)) = self.adt_field_by_name(ty, "pred")? else {
            return Ok(None);
        };
        let Some((fin_off, _)) = self.adt_field_by_name(ty, "finished")? else {
            return Ok(None);
        };
        if !self.world.tys.kind(v_ty).is_ref() || self.world.tys.kind(self.world.tys.inner(v_ty)) != K::Slice {
            return Ok(None);
        }
        Ok(Some((base + v_off, v_ty, base + pred_off, pred_ty, base + fin_off, inclusive)))
    }

    #[allow(clippy::type_complexity)]
    pub(super) fn while_iter_offsets(&mut self, ty: Ty) -> R<Option<(u64, Ty, u64, u64, Ty)>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if !matches!(
            self.world.path_small(adt).as_str(),
            "core::iter::adapters::skip_while::SkipWhile" | "core::iter::adapters::take_while::TakeWhile"
        ) {
            return Ok(None);
        }
        let Some((iter_off, iter_ty)) = self.adt_field_by_name(ty, "iter")? else {
            return Ok(None);
        };
        let Some((flag_off, _)) = self.adt_field_by_name(ty, "flag")? else {
            return Ok(None);
        };
        let Some((pred_off, pred_ty)) = self.adt_field_by_name(ty, "predicate")? else {
            return Ok(None);
        };
        Ok(Some((iter_off, iter_ty, flag_off, pred_off, pred_ty)))
    }

    pub(super) fn vec_deque_drain_offsets(&mut self, ty: Ty) -> R<Option<(u64, u64, u64, Ty)>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        if self.world.path_small(self.world.tys.a(ty)) != "alloc::collections::vec_deque::drain::Drain" {
            return Ok(None);
        }
        let Some((dq_off, dq_nn_ty)) = self.field_offset_by_name(ty, "deque")? else {
            return Ok(None);
        };
        let Some((idx_off, _)) = self.field_offset_by_name(ty, "idx")? else {
            return Ok(None);
        };
        let Some((rem_off, _)) = self.field_offset_by_name(ty, "remaining")? else {
            return Ok(None);
        };
        if self.world.tys.kind(dq_nn_ty) != K::Adt || self.world.tys.args_of(dq_nn_ty).is_empty() {
            return Ok(None);
        }
        let dq_ty = self.world.tys.arg(dq_nn_ty, 0);
        if self.vec_deque_field_offsets(dq_ty)?.is_none() {
            return Ok(None);
        }
        Ok(Some((dq_off, idx_off, rem_off, dq_ty)))
    }

    pub(super) fn str_split_ascii_ws_offsets(&mut self, ty: Ty) -> R<Option<(u64, u64)>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        if self.world.path_small(self.world.tys.a(ty)) != "core::str::iter::SplitAsciiWhitespace" {
            return Ok(None);
        }
        let Some((m_off, map_ty)) = self.adt_field_by_name(ty, "inner")? else {
            return Ok(None);
        };
        let Some((f_rel, filt_ty)) = self.adt_field_by_name(map_ty, "iter")? else {
            return Ok(None);
        };
        let Some((s_rel, split_ty)) = self.adt_field_by_name(filt_ty, "iter")? else {
            return Ok(None);
        };
        let Some((v_rel, _)) = self.adt_field_by_name(split_ty, "v")? else {
            return Ok(None);
        };
        let Some((fin_rel, _)) = self.adt_field_by_name(split_ty, "finished")? else {
            return Ok(None);
        };
        let base = m_off + f_rel + s_rel;
        Ok(Some((base + v_rel, base + fin_rel)))
    }

    fn filter_map_callable(&self, mut ty: Ty) -> Ty {
        while self.world.tys.kind(ty).is_ref() {
            ty = self.world.tys.inner(ty);
        }
        ty
    }

    pub(super) fn filter_map_iter_offsets(&mut self, ty: Ty) -> R<Option<MapIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        if p != "core::iter::adapters::filter_map::FilterMap" && p != "core::iter::FilterMap" {
            return Ok(None);
        }
        self.iter_and_fn_offsets(ty)
    }

    pub(super) fn emit_inspect_next(&mut self, addr: Value, inspect: MapIterOffsets, ret_ty: Ty, expr: u32, back: bool) -> R<Option<V>> {
        let item_ty = self.world.tys.arg(ret_ty, 0);
        if self.iter_item_ty(inspect.iter_ty)? != Some(item_ty) {
            return Ok(None);
        }
        let inner = self.ptr_add(addr, inspect.iter_off);
        let next = if back {
            self.emit_iter_next_back(inner, inspect.iter_ty, ret_ty, expr)?
        } else {
            self.emit_iter_next(inner, inspect.iter_ty, ret_ty, expr)?
        };
        let Some(value) = next else { return Ok(None) };
        if self.dead() {
            return Ok(Some(V::Zst));
        }
        let option = self.spill(value, ret_ty)?;
        let some = self
            .adt_variant_by_name(self.world.tys.a(ret_ty), "Some")
            .ok_or(Error::Unsupported("Option::Some", expr))?;
        let present = self
            .variant_test(option, ret_ty, some)?
            .ok_or(Error::Unsupported("Inspect item", expr))?;
        let visit = self.b.create_block();
        let done = self.b.create_block();
        self.b.brif(present, visit, &[], done, &[]);
        self.b.switch_to_block(visit);
        let item = self.project_field_any(option, ret_ty, some, 0, expr)?;
        let ptr = self.place_addr(item, item_ty, expr)?;
        let arg = (V::Scalar(ptr), self.world.tys.reference(item_ty, false));
        let callback = self.ptr_add(addr, inspect.f_off);
        self.call_iter_fn(callback, inspect.f_ty, &[arg], Tys::UNIT, expr)?;
        if !self.dead() {
            self.b.jump(done, &[]);
        }
        self.b.switch_to_block(done);
        self.read(option, ret_ty).map(Some)
    }

    pub(super) fn try_lower_iter_adapter_clone(&mut self, ptr: Value, ty: Ty, clone_def: u32, expr: u32) -> R<Option<V>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if !matches!(
            self.world.path_small(adt).as_str(),
            "core::str::iter::Chars"
                | "core::iter::sources::once::Once"
                | "core::option::IntoIter"
                | "core::option::Item"
                | "core::str::iter::CharIndices"
                | "core::str::iter::Bytes"
                | "core::iter::adapters::inspect::Inspect"
                | "core::iter::adapters::map::Map"
                | "core::iter::Map"
                | "core::iter::adapters::rev::Rev"
                | "core::iter::Rev"
                | "core::iter::adapters::enumerate::Enumerate"
                | "core::iter::Enumerate"
                | "core::iter::adapters::skip::Skip"
                | "core::iter::Skip"
                | "core::iter::adapters::take::Take"
                | "core::iter::Take"
                | "core::iter::adapters::zip::Zip"
                | "core::iter::Zip"
                | "core::iter::adapters::chain::Chain"
                | "core::iter::Chain"
                | "core::iter::adapters::cloned::Cloned"
                | "core::iter::Cloned"
                | "core::iter::adapters::copied::Copied"
                | "core::iter::Copied"
                | "core::iter::adapters::filter::Filter"
                | "core::iter::Filter"
        ) {
            return Ok(None);
        }
        self.world.load_adt(adt);
        let (lay, ftys) = self.field_layout(ty, NONE)?;
        if ftys.is_empty() || lay.offsets.len() < ftys.len() {
            return Ok(None);
        }
        let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
        for (index, &raw_fty) in ftys.iter().enumerate() {
            let fty = self.world.normalize_deep(raw_fty);
            let skip = match self.world.tys.kind(fty) {
                K::FnDef => true,
                K::Adt => self.world.path_small(self.world.tys.a(fty)) == "core::marker::PhantomData",
                _ => false,
            };
            if skip {
                continue;
            }
            let src = self.ptr_add(ptr, lay.offsets[index]);
            let cloned = self.lower_clone_value(src, fty, clone_def, expr)?;
            if self.dead() {
                return Ok(Some(V::Zst));
            }
            let dst = self.ptr_add(slot, lay.offsets[index]);
            self.store(Place::Mem(dst, None), cloned, fty)?;
        }
        self.canonical_owned(slot, ty).map(Some)
    }

    pub(super) fn filter_iter_offsets(&mut self, ty: Ty) -> R<Option<FilterIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        if p != "core::iter::adapters::filter::Filter" && p != "core::iter::Filter" {
            return Ok(None);
        }
        let Some((iter_off, iter_ty)) = self.adt_field_by_name(ty, "iter")? else {
            return Ok(None);
        };
        let Some((pred_off, pred_ty)) = self.adt_field_by_name(ty, "predicate")? else {
            return Ok(None);
        };
        Ok(Some(FilterIterOffsets {
            iter_off,
            pred_off,
            iter_ty,
            pred_ty,
        }))
    }

    pub(super) fn take_iter_offsets(&mut self, ty: Ty) -> R<Option<TakeIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        if p != "core::iter::adapters::take::Take" && p != "core::iter::Take" {
            return Ok(None);
        }
        let Some((iter_off, iter_ty)) = self.adt_field_by_name(ty, "iter")? else {
            return Ok(None);
        };
        let Some((n_off, _)) = self.adt_field_by_name(ty, "n")? else {
            return Ok(None);
        };
        Ok(Some(TakeIterOffsets { iter_off, n_off, iter_ty }))
    }

    pub(super) fn copied_iter_offsets(&mut self, ty: Ty) -> R<Option<CopiedIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        if p != "core::iter::adapters::copied::Copied" && p != "core::iter::Copied" {
            return Ok(None);
        }
        let Some((it_off, it_ty)) = self.adt_field_by_name(ty, "it")? else {
            return Ok(None);
        };
        let Some(ref_item) = self.iter_item_ty(it_ty)? else {
            return Ok(None);
        };
        if !self.world.tys.kind(ref_item).is_ref() {
            return Ok(None);
        }
        let elem_ty = self.world.tys.inner(ref_item);
        Ok(Some(CopiedIterOffsets { it_off, it_ty, elem_ty }))
    }

    pub(super) fn cloned_iter_offsets(&mut self, ty: Ty) -> R<Option<ClonedIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        if p != "core::iter::adapters::cloned::Cloned" && p != "core::iter::Cloned" {
            return Ok(None);
        }
        let Some((it_off, it_ty)) = self.adt_field_by_name(ty, "it")? else {
            return Ok(None);
        };
        let Some(ref_item) = self.iter_item_ty(it_ty)? else {
            return Ok(None);
        };
        if !self.world.tys.kind(ref_item).is_ref() {
            return Ok(None);
        }
        let elem_ty = self.world.tys.inner(ref_item);
        Ok(Some(ClonedIterOffsets { it_off, it_ty, elem_ty }))
    }

    fn split_internal_char_offsets(&mut self, inner_ty: Ty, base_off: u64) -> R<Option<StrSplitCharIterOffsets>> {
        let Some((start_rel, _)) = self.adt_field_by_name(inner_ty, "start")? else {
            return Ok(None);
        };
        let Some((end_rel, _)) = self.adt_field_by_name(inner_ty, "end")? else {
            return Ok(None);
        };
        let Some((allow_rel, _)) = self.adt_field_by_name(inner_ty, "allow_trailing_empty")? else {
            return Ok(None);
        };
        let Some((fin_rel, _)) = self.adt_field_by_name(inner_ty, "finished")? else {
            return Ok(None);
        };
        let Some((matcher_rel, matcher_ty)) = self.adt_field_by_name(inner_ty, "matcher")? else {
            return Ok(None);
        };
        if self.world.tys.kind(matcher_ty) != K::Adt {
            return Ok(None);
        }
        let mpath = self.world.path(self.world.tys.a(matcher_ty));
        if mpath != "core::str::pattern::CharSearcher" {
            return Ok(None);
        }
        let matcher_off = base_off + matcher_rel;
        let Some((hs_rel, _)) = self.adt_field_by_name(matcher_ty, "haystack")? else {
            return Ok(None);
        };
        let Some((fg_rel, _)) = self.adt_field_by_name(matcher_ty, "finger")? else {
            return Ok(None);
        };
        let Some((fgb_rel, _)) = self.adt_field_by_name(matcher_ty, "finger_back")? else {
            return Ok(None);
        };
        let Some((nd_rel, _)) = self.adt_field_by_name(matcher_ty, "needle")? else {
            return Ok(None);
        };
        let Some((u8sz_rel, _)) = self.adt_field_by_name(matcher_ty, "utf8_size")? else {
            return Ok(None);
        };
        let Some((u8enc_rel, _)) = self.adt_field_by_name(matcher_ty, "utf8_encoded")? else {
            return Ok(None);
        };
        Ok(Some(StrSplitCharIterOffsets {
            start_off: base_off + start_rel,
            end_off: base_off + end_rel,
            allow_trailing_off: base_off + allow_rel,
            finished_off: base_off + fin_rel,
            haystack_off: matcher_off + hs_rel,
            finger_off: matcher_off + fg_rel,
            finger_back_off: matcher_off + fgb_rel,
            needle_off: matcher_off + nd_rel,
            utf8_size_off: matcher_off + u8sz_rel,
            utf8_encoded_off: matcher_off + u8enc_rel,
        }))
    }

    pub(super) fn str_split_inclusive_char_iter_offsets(&mut self, ty: Ty) -> R<Option<StrSplitCharIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "core::str::iter::SplitInclusive" {
            return Ok(None);
        }
        self.world.load_adt(adt);
        let (lay, ftys) = self.field_layout(ty, NONE)?;
        if ftys.len() != 1 {
            return Ok(None);
        }
        self.split_internal_char_offsets(ftys[0], lay.offsets[0])
    }

    pub(super) fn str_rsplit_char_iter_offsets(&mut self, ty: Ty) -> R<Option<StrSplitCharIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "core::str::iter::RSplit" {
            return Ok(None);
        }
        self.world.load_adt(adt);
        let (lay, ftys) = self.field_layout(ty, NONE)?;
        if ftys.len() != 1 {
            return Ok(None);
        }
        self.split_internal_char_offsets(ftys[0], lay.offsets[0])
    }

    pub(super) fn str_rsplitn_char_iter_offsets(&mut self, ty: Ty) -> R<Option<StrSplitNCharIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "core::str::iter::RSplitN" {
            return Ok(None);
        }
        self.world.load_adt(adt);
        let (lay, ftys) = self.field_layout(ty, NONE)?;
        if ftys.len() != 1 {
            return Ok(None);
        }
        let n_off = lay.offsets[0];
        let n_ty = ftys[0];
        let Some((iter_rel, iter_ty)) = self.adt_field_by_name(n_ty, "iter")? else {
            return Ok(None);
        };
        let Some((count_rel, _)) = self.adt_field_by_name(n_ty, "count")? else {
            return Ok(None);
        };
        let Some(sp) = self.split_internal_char_offsets(iter_ty, n_off + iter_rel)? else {
            return Ok(None);
        };
        Ok(Some(StrSplitNCharIterOffsets {
            sp,
            count_off: n_off + count_rel,
        }))
    }

    pub(super) fn str_splitn_char_iter_offsets(&mut self, ty: Ty) -> R<Option<StrSplitNCharIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "core::str::iter::SplitN" {
            return Ok(None);
        }
        self.world.load_adt(adt);
        let (lay, ftys) = self.field_layout(ty, NONE)?;
        if ftys.len() != 1 {
            return Ok(None);
        }
        let n_off = lay.offsets[0];
        let n_ty = ftys[0];
        let Some((iter_rel, iter_ty)) = self.adt_field_by_name(n_ty, "iter")? else {
            return Ok(None);
        };
        let Some((count_rel, _)) = self.adt_field_by_name(n_ty, "count")? else {
            return Ok(None);
        };
        let Some(sp) = self.split_internal_char_offsets(iter_ty, n_off + iter_rel)? else {
            return Ok(None);
        };
        Ok(Some(StrSplitNCharIterOffsets {
            sp,
            count_off: n_off + count_rel,
        }))
    }

    pub(super) fn str_split_pred_iter_offsets(&mut self, ty: Ty) -> R<Option<StrSplitPredIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        let (inclusive, terminator) = if p == "core::str::iter::Split" || p == "core::str::iter::SplitN" {
            (false, false)
        } else if p == "core::str::iter::SplitInclusive" {
            (true, false)
        } else if p == "core::str::iter::SplitTerminator" {
            (false, true)
        } else {
            return Ok(None);
        };
        self.world.load_adt(adt);
        let (lay, ftys) = self.field_layout(ty, NONE)?;
        if ftys.len() != 1 {
            return Ok(None);
        }
        let (inner_off, inner_ty, count_off) = if p == "core::str::iter::SplitN" {
            let Some((iter, iter_ty)) = self.adt_field_by_name(ftys[0], "iter")? else {
                return Ok(None);
            };
            let Some((count, Tys::USIZE)) = self.adt_field_by_name(ftys[0], "count")? else {
                return Ok(None);
            };
            (lay.offsets[0] + iter, iter_ty, Some(lay.offsets[0] + count))
        } else {
            (lay.offsets[0], ftys[0], None)
        };
        let Some((start_rel, _)) = self.adt_field_by_name(inner_ty, "start")? else {
            return Ok(None);
        };
        let Some((end_rel, _)) = self.adt_field_by_name(inner_ty, "end")? else {
            return Ok(None);
        };
        let Some((allow_rel, _)) = self.adt_field_by_name(inner_ty, "allow_trailing_empty")? else {
            return Ok(None);
        };
        let Some((fin_rel, _)) = self.adt_field_by_name(inner_ty, "finished")? else {
            return Ok(None);
        };
        let Some((matcher_rel, matcher_ty)) = self.adt_field_by_name(inner_ty, "matcher")? else {
            return Ok(None);
        };
        if self.world.tys.kind(matcher_ty) != K::Adt
            || self.world.path_small(self.world.tys.a(matcher_ty)) != "core::str::pattern::CharPredicateSearcher"
        {
            return Ok(None);
        }
        let matcher_off = inner_off + matcher_rel;
        self.world.load_adt(self.world.tys.a(matcher_ty));
        let (mlay, mftys) = self.field_layout(matcher_ty, NONE)?;
        if mftys.len() != 1 {
            return Ok(None);
        }
        let mc_off = matcher_off + mlay.offsets[0];
        let mc_ty = self.world.normalize_deep(mftys[0]);
        let Some((hs_rel, _)) = self.adt_field_by_name(mc_ty, "haystack")? else {
            return Ok(None);
        };
        let Some((ce_rel, ce_ty)) = self.adt_field_by_name(mc_ty, "char_eq")? else {
            return Ok(None);
        };
        Ok(Some(StrSplitPredIterOffsets {
            count_off,
            start_off: inner_off + start_rel,
            end_off: inner_off + end_rel,
            allow_trailing_off: inner_off + allow_rel,
            finished_off: inner_off + fin_rel,
            haystack_off: mc_off + hs_rel,
            pred_off: mc_off + ce_rel,
            pred_ty: ce_ty,
            inclusive,
            terminator,
        }))
    }

    pub(super) fn step_by_iter_offsets(&mut self, ty: Ty) -> R<Option<StepByIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "core::iter::adapters::step_by::StepBy" {
            return Ok(None);
        }
        let Some((iter_off, iter_ty)) = self.adt_field_by_name(ty, "iter")? else {
            return Ok(None);
        };
        let Some((step_minus_one_off, _)) = self.adt_field_by_name(ty, "step_minus_one")? else {
            return Ok(None);
        };
        let Some((first_take_off, _)) = self.adt_field_by_name(ty, "first_take")? else {
            return Ok(None);
        };
        Ok(Some(StepByIterOffsets {
            iter_off,
            iter_ty,
            step_minus_one_off,
            first_take_off,
        }))
    }

    pub(super) fn str_split_str_iter_offsets(&mut self, ty: Ty) -> R<Option<StrSplitStrIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        let (inclusive, reverse) = if p == "core::str::iter::Split" {
            (false, false)
        } else if p == "core::str::iter::SplitInclusive" {
            (true, false)
        } else if p == "core::str::iter::RSplit" {
            (false, true)
        } else {
            return Ok(None);
        };
        self.world.load_adt(adt);
        let (lay, ftys) = self.field_layout(ty, NONE)?;
        if ftys.len() != 1 {
            return Ok(None);
        }
        let inner_off = lay.offsets[0];
        let inner_ty = ftys[0];
        let Some((start_rel, _)) = self.adt_field_by_name(inner_ty, "start")? else {
            return Ok(None);
        };
        let Some((end_rel, _)) = self.adt_field_by_name(inner_ty, "end")? else {
            return Ok(None);
        };
        let Some((allow_rel, _)) = self.adt_field_by_name(inner_ty, "allow_trailing_empty")? else {
            return Ok(None);
        };
        let Some((fin_rel, _)) = self.adt_field_by_name(inner_ty, "finished")? else {
            return Ok(None);
        };
        let Some((matcher_rel, matcher_ty)) = self.adt_field_by_name(inner_ty, "matcher")? else {
            return Ok(None);
        };
        if self.world.tys.kind(matcher_ty) != K::Adt
            || self.world.path_small(self.world.tys.a(matcher_ty)) != "core::str::pattern::StrSearcher"
        {
            return Ok(None);
        }
        let matcher_off = inner_off + matcher_rel;
        let Some((hs_rel, _)) = self.adt_field_by_name(matcher_ty, "haystack")? else {
            return Ok(None);
        };
        let Some((nd_rel, _)) = self.adt_field_by_name(matcher_ty, "needle")? else {
            return Ok(None);
        };
        Ok(Some(StrSplitStrIterOffsets {
            start_off: inner_off + start_rel,
            end_off: inner_off + end_rel,
            allow_trailing_off: inner_off + allow_rel,
            finished_off: inner_off + fin_rel,
            haystack_off: matcher_off + hs_rel,
            needle_off: matcher_off + nd_rel,
            inclusive,
            reverse,
        }))
    }

    pub(super) fn str_splitn_str_iter_offsets(&mut self, ty: Ty) -> R<Option<(StrSplitStrIterOffsets, u64)>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "core::str::iter::SplitN" {
            return Ok(None);
        }
        self.world.load_adt(adt);
        let (lay, ftys) = self.field_layout(ty, NONE)?;
        if ftys.len() != 1 {
            return Ok(None);
        }
        let n_off = lay.offsets[0];
        let n_ty = ftys[0];
        let Some((iter_rel, inner_ty)) = self.adt_field_by_name(n_ty, "iter")? else {
            return Ok(None);
        };
        let Some((count_rel, _)) = self.adt_field_by_name(n_ty, "count")? else {
            return Ok(None);
        };
        let inner_off = n_off + iter_rel;
        let Some((start_rel, _)) = self.adt_field_by_name(inner_ty, "start")? else {
            return Ok(None);
        };
        let Some((end_rel, _)) = self.adt_field_by_name(inner_ty, "end")? else {
            return Ok(None);
        };
        let Some((allow_rel, _)) = self.adt_field_by_name(inner_ty, "allow_trailing_empty")? else {
            return Ok(None);
        };
        let Some((fin_rel, _)) = self.adt_field_by_name(inner_ty, "finished")? else {
            return Ok(None);
        };
        let Some((matcher_rel, matcher_ty)) = self.adt_field_by_name(inner_ty, "matcher")? else {
            return Ok(None);
        };
        if self.world.tys.kind(matcher_ty) != K::Adt
            || self.world.path_small(self.world.tys.a(matcher_ty)) != "core::str::pattern::StrSearcher"
        {
            return Ok(None);
        }
        let matcher_off = inner_off + matcher_rel;
        let Some((hs_rel, _)) = self.adt_field_by_name(matcher_ty, "haystack")? else {
            return Ok(None);
        };
        let Some((nd_rel, _)) = self.adt_field_by_name(matcher_ty, "needle")? else {
            return Ok(None);
        };
        Ok(Some((
            StrSplitStrIterOffsets {
                start_off: inner_off + start_rel,
                end_off: inner_off + end_rel,
                allow_trailing_off: inner_off + allow_rel,
                finished_off: inner_off + fin_rel,
                haystack_off: matcher_off + hs_rel,
                needle_off: matcher_off + nd_rel,
                inclusive: false,
                reverse: false,
            },
            n_off + count_rel,
        )))
    }

    pub(super) fn str_split_char_arr_iter_offsets(&mut self, ty: Ty) -> R<Option<StrSplitCharArrIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        let inclusive = if matches!(p.as_str(), "core::str::iter::Split" | "core::str::iter::RSplit") {
            false
        } else if p == "core::str::iter::SplitInclusive" {
            true
        } else {
            return Ok(None);
        };
        self.world.load_adt(adt);
        let (lay, ftys) = self.field_layout(ty, NONE)?;
        if ftys.len() != 1 {
            return Ok(None);
        }
        let inner_off = lay.offsets[0];
        let inner_ty = ftys[0];
        let Some((start_rel, _)) = self.adt_field_by_name(inner_ty, "start")? else {
            return Ok(None);
        };
        let Some((end_rel, _)) = self.adt_field_by_name(inner_ty, "end")? else {
            return Ok(None);
        };
        let Some((allow_rel, _)) = self.adt_field_by_name(inner_ty, "allow_trailing_empty")? else {
            return Ok(None);
        };
        let Some((fin_rel, _)) = self.adt_field_by_name(inner_ty, "finished")? else {
            return Ok(None);
        };
        let Some((matcher_rel, matcher_ty)) = self.adt_field_by_name(inner_ty, "matcher")? else {
            return Ok(None);
        };
        if self.world.tys.kind(matcher_ty) != K::Adt
            || self.world.path_small(self.world.tys.a(matcher_ty)) != "core::str::pattern::CharArraySearcher"
        {
            return Ok(None);
        }
        let matcher_off = inner_off + matcher_rel;
        self.world.load_adt(self.world.tys.a(matcher_ty));
        let (mlay, mftys) = self.field_layout(matcher_ty, NONE)?;
        if mftys.len() != 1 {
            return Ok(None);
        }
        let mc_off = matcher_off + mlay.offsets[0];
        let mc_ty = self.world.normalize_deep(mftys[0]);
        let Some((hs_rel, _)) = self.adt_field_by_name(mc_ty, "haystack")? else {
            return Ok(None);
        };
        let Some((ce_rel, ce_ty)) = self.adt_field_by_name(mc_ty, "char_eq")? else {
            return Ok(None);
        };
        if self.world.tys.kind(ce_ty) != K::Array || self.world.tys.inner(ce_ty) != Tys::CHAR {
            return Ok(None);
        }
        let arr_len = self.world.tys.b(ce_ty) as u64;
        Ok(Some(StrSplitCharArrIterOffsets {
            start_off: inner_off + start_rel,
            end_off: inner_off + end_rel,
            allow_trailing_off: inner_off + allow_rel,
            finished_off: inner_off + fin_rel,
            haystack_off: mc_off + hs_rel,
            char_eq_off: mc_off + ce_rel,
            arr_len,
            inclusive,
        }))
    }

    fn str_search_iter_offsets(&mut self, ty: Ty, expected_path: &str) -> R<Option<StrMatchIndicesIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != expected_path {
            return Ok(None);
        }
        self.world.load_adt(adt);
        let (lay, ftys) = self.field_layout(ty, NONE)?;
        if ftys.len() != 1 {
            return Ok(None);
        }
        let mi_off = lay.offsets[0];
        let mi_ty = self.world.normalize_deep(ftys[0]);
        if self.world.tys.kind(mi_ty) != K::Adt {
            return Ok(None);
        }
        self.world.load_adt(self.world.tys.a(mi_ty));
        let (mlay, mftys) = self.field_layout(mi_ty, NONE)?;
        if mftys.len() != 1 {
            return Ok(None);
        }
        let s_off = mi_off + mlay.offsets[0];
        let s_ty = self.world.normalize_deep(mftys[0]);
        if self.world.tys.kind(s_ty) != K::Adt || self.world.path_small(self.world.tys.a(s_ty)) != "core::str::pattern::StrSearcher" {
            return Ok(None);
        }
        let Some((hs_rel, _)) = self.adt_field_by_name(s_ty, "haystack")? else {
            return Ok(None);
        };
        let Some((nd_rel, _)) = self.adt_field_by_name(s_ty, "needle")? else {
            return Ok(None);
        };
        let Some((sr_rel, sr_ty)) = self.adt_field_by_name(s_ty, "searcher")? else {
            return Ok(None);
        };
        let sr_lay = self.lay(sr_ty)?;
        if sr_lay.size < 8 || sr_lay.align < 8 {
            return Ok(None);
        }
        Ok(Some(StrMatchIndicesIterOffsets {
            haystack_off: s_off + hs_rel,
            needle_off: s_off + nd_rel,
            pos_off: s_off + sr_rel,
        }))
    }

    pub(super) fn str_matches_iter_offsets(&mut self, ty: Ty) -> R<Option<StrMatchIndicesIterOffsets>> {
        self.str_search_iter_offsets(ty, "core::str::iter::Matches")
    }

    pub(super) fn str_matches_char_iter_offsets(&mut self, ty: Ty) -> R<Option<StrSplitCharIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "core::str::iter::Matches" {
            return Ok(None);
        }
        self.world.load_adt(adt);
        let (lay, ftys) = self.field_layout(ty, NONE)?;
        if ftys.len() != 1 {
            return Ok(None);
        }
        let mi_off = lay.offsets[0];
        let mi_ty = self.world.normalize_deep(ftys[0]);
        if self.world.tys.kind(mi_ty) != K::Adt {
            return Ok(None);
        }
        self.world.load_adt(self.world.tys.a(mi_ty));
        let (mlay, mftys) = self.field_layout(mi_ty, NONE)?;
        if mftys.len() != 1 {
            return Ok(None);
        }
        let s_off = mi_off + mlay.offsets[0];
        let s_ty = self.world.normalize_deep(mftys[0]);
        if self.world.tys.kind(s_ty) != K::Adt || self.world.path_small(self.world.tys.a(s_ty)) != "core::str::pattern::CharSearcher" {
            return Ok(None);
        }
        let Some((hs_rel, _)) = self.adt_field_by_name(s_ty, "haystack")? else {
            return Ok(None);
        };
        let Some((fg_rel, _)) = self.adt_field_by_name(s_ty, "finger")? else {
            return Ok(None);
        };
        let Some((fb_rel, _)) = self.adt_field_by_name(s_ty, "finger_back")? else {
            return Ok(None);
        };
        let Some((nd_rel, _)) = self.adt_field_by_name(s_ty, "needle")? else {
            return Ok(None);
        };
        let Some((sz_rel, _)) = self.adt_field_by_name(s_ty, "utf8_size")? else {
            return Ok(None);
        };
        let Some((enc_rel, _)) = self.adt_field_by_name(s_ty, "utf8_encoded")? else {
            return Ok(None);
        };
        Ok(Some(StrSplitCharIterOffsets {
            start_off: 0,
            end_off: 0,
            allow_trailing_off: 0,
            finished_off: 0,
            haystack_off: s_off + hs_rel,
            finger_off: s_off + fg_rel,
            finger_back_off: s_off + fb_rel,
            needle_off: s_off + nd_rel,
            utf8_size_off: s_off + sz_rel,
            utf8_encoded_off: s_off + enc_rel,
        }))
    }

    #[allow(clippy::type_complexity)]
    pub(super) fn vec_deque_iter_offsets(&mut self, ty: Ty) -> R<Option<(u64, Ty, u64, Ty, Ty)>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let p = self.world.path_small(self.world.tys.a(ty));
        if p != "alloc::collections::vec_deque::iter::Iter" && p != "alloc::collections::vec_deque::iter_mut::IterMut" {
            return Ok(None);
        }
        let Some((i1_off, i1_ty)) = self.field_offset_by_name(ty, "i1")? else {
            return Ok(None);
        };
        let Some((i2_off, i2_ty)) = self.field_offset_by_name(ty, "i2")? else {
            return Ok(None);
        };
        let Some(item_ty) = self.iter_item_ty(i1_ty)? else {
            return Ok(None);
        };
        Ok(Some((i1_off, i1_ty, i2_off, i2_ty, item_ty)))
    }

    #[allow(clippy::type_complexity)]
    fn buf_reader_offsets(&mut self, ty: Ty) -> R<Option<(u64, u64, u64, u64, Ty)>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        if self.world.path_small(self.world.tys.a(ty)) != "alloc::io::buffered::bufreader::BufReader" {
            return Ok(None);
        }
        let Some((buf_off, buf_ty)) = self.field_offset_by_name(ty, "buf")? else {
            return Ok(None);
        };
        let Some((inner_off, inner_ty)) = self.field_offset_by_name(ty, "inner")? else {
            return Ok(None);
        };
        let Some((box_rel, _)) = self.field_offset_by_name(buf_ty, "buf")? else {
            return Ok(None);
        };
        let Some((pos_rel, _)) = self.field_offset_by_name(buf_ty, "pos")? else {
            return Ok(None);
        };
        let Some((filled_rel, _)) = self.field_offset_by_name(buf_ty, "filled")? else {
            return Ok(None);
        };
        Ok(Some((
            buf_off + box_rel,
            buf_off + pos_rel,
            buf_off + filled_rel,
            inner_off,
            inner_ty,
        )))
    }

    pub(super) fn str_match_indices_iter_offsets(&mut self, ty: Ty) -> R<Option<StrMatchIndicesIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "core::str::iter::MatchIndices" {
            return Ok(None);
        }
        self.world.load_adt(adt);
        let (lay, ftys) = self.field_layout(ty, NONE)?;
        if ftys.len() != 1 {
            return Ok(None);
        }
        let mi_off = lay.offsets[0];
        let mi_ty = self.world.normalize_deep(ftys[0]);
        if self.world.tys.kind(mi_ty) != K::Adt {
            return Ok(None);
        }
        self.world.load_adt(self.world.tys.a(mi_ty));
        let (mlay, mftys) = self.field_layout(mi_ty, NONE)?;
        if mftys.len() != 1 {
            return Ok(None);
        }
        let s_off = mi_off + mlay.offsets[0];
        let s_ty = self.world.normalize_deep(mftys[0]);
        if self.world.tys.kind(s_ty) != K::Adt || self.world.path_small(self.world.tys.a(s_ty)) != "core::str::pattern::StrSearcher" {
            return Ok(None);
        }
        let Some((hs_rel, _)) = self.adt_field_by_name(s_ty, "haystack")? else {
            return Ok(None);
        };
        let Some((nd_rel, _)) = self.adt_field_by_name(s_ty, "needle")? else {
            return Ok(None);
        };
        let Some((sr_rel, sr_ty)) = self.adt_field_by_name(s_ty, "searcher")? else {
            return Ok(None);
        };
        let sr_lay = self.lay(sr_ty)?;
        if sr_lay.size < 8 || sr_lay.align < 8 {
            return Ok(None);
        }
        Ok(Some(StrMatchIndicesIterOffsets {
            haystack_off: s_off + hs_rel,
            needle_off: s_off + nd_rel,
            pos_off: s_off + sr_rel,
        }))
    }

    pub(super) fn str_match_indices_char_iter_offsets(&mut self, ty: Ty) -> R<Option<StrSplitCharIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if !matches!(
            self.world.path_small(adt).as_str(),
            "core::str::iter::MatchIndices" | "core::str::iter::RMatchIndices"
        ) {
            return Ok(None);
        }
        self.world.load_adt(adt);
        let (lay, ftys) = self.field_layout(ty, NONE)?;
        if ftys.len() != 1 {
            return Ok(None);
        }
        let mi_off = lay.offsets[0];
        let mi_ty = self.world.normalize_deep(ftys[0]);
        if self.world.tys.kind(mi_ty) != K::Adt {
            return Ok(None);
        }
        self.world.load_adt(self.world.tys.a(mi_ty));
        let (mlay, mftys) = self.field_layout(mi_ty, NONE)?;
        if mftys.len() != 1 {
            return Ok(None);
        }
        let s_off = mi_off + mlay.offsets[0];
        let s_ty = self.world.normalize_deep(mftys[0]);
        if self.world.tys.kind(s_ty) != K::Adt || self.world.path_small(self.world.tys.a(s_ty)) != "core::str::pattern::CharSearcher" {
            return Ok(None);
        }
        let Some((hs_rel, _)) = self.adt_field_by_name(s_ty, "haystack")? else {
            return Ok(None);
        };
        let Some((fg_rel, _)) = self.adt_field_by_name(s_ty, "finger")? else {
            return Ok(None);
        };
        let Some((fb_rel, _)) = self.adt_field_by_name(s_ty, "finger_back")? else {
            return Ok(None);
        };
        let Some((nd_rel, _)) = self.adt_field_by_name(s_ty, "needle")? else {
            return Ok(None);
        };
        let Some((us_rel, _)) = self.adt_field_by_name(s_ty, "utf8_size")? else {
            return Ok(None);
        };
        let Some((ue_rel, _)) = self.adt_field_by_name(s_ty, "utf8_encoded")? else {
            return Ok(None);
        };
        Ok(Some(StrSplitCharIterOffsets {
            start_off: 0,
            end_off: 0,
            allow_trailing_off: 0,
            finished_off: 0,
            haystack_off: s_off + hs_rel,
            finger_off: s_off + fg_rel,
            finger_back_off: s_off + fb_rel,
            needle_off: s_off + nd_rel,
            utf8_size_off: s_off + us_rel,
            utf8_encoded_off: s_off + ue_rel,
        }))
    }

    pub(super) fn escape_default_offsets(&mut self, ty: Ty) -> R<Option<EscapeDefaultOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let item = match self.world.path_small(adt).as_str() {
            "core::ascii::EscapeDefault" => Tys::U8,
            "core::char::EscapeDefault" => Tys::CHAR,
            _ => return Ok(None),
        };
        self.world.load_adt(adt);
        let (lay, ftys) = self.field_layout(ty, NONE)?;
        if ftys.len() != 1 {
            return Ok(None);
        }
        let inner_off = lay.offsets[0];
        let inner_ty = ftys[0];
        let Some((data_rel, _)) = self.adt_field_by_name(inner_ty, "data")? else {
            return Ok(None);
        };
        let Some((alive_rel, alive_ty)) = self.adt_field_by_name(inner_ty, "alive")? else {
            return Ok(None);
        };
        let Some((start_rel, _)) = self.adt_field_by_name(alive_ty, "start")? else {
            return Ok(None);
        };
        let Some((end_rel, _)) = self.adt_field_by_name(alive_ty, "end")? else {
            return Ok(None);
        };
        Ok(Some(EscapeDefaultOffsets {
            item,
            data_off: inner_off + data_rel,
            start_off: inner_off + alive_rel + start_rel,
            end_off: inner_off + alive_rel + end_rel,
        }))
    }

    pub(super) fn str_bytes_iter_offsets(&mut self, ty: Ty) -> R<Option<StrBytesIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "core::str::iter::Bytes" {
            return Ok(None);
        }
        self.world.load_adt(adt);
        let (lay, ftys) = self.field_layout(ty, NONE)?;
        if ftys.len() != 1 {
            return Ok(None);
        }
        Ok(Some(StrBytesIterOffsets {
            inner_off: lay.offsets[0],
            inner_ty: ftys[0],
        }))
    }

    pub(super) fn str_split_char_iter_offsets(&mut self, ty: Ty) -> R<Option<StrSplitCharIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if !matches!(
            self.world.path_small(adt).as_str(),
            "core::str::iter::Split" | "core::str::iter::SplitTerminator"
        ) {
            return Ok(None);
        }
        self.world.load_adt(adt);
        let (lay, ftys) = self.field_layout(ty, NONE)?;
        if ftys.len() != 1 {
            return Ok(None);
        }
        let si_off = lay.offsets[0];
        let si_ty = ftys[0];
        let Some((start_rel, _)) = self.adt_field_by_name(si_ty, "start")? else {
            return Ok(None);
        };
        let Some((end_rel, _)) = self.adt_field_by_name(si_ty, "end")? else {
            return Ok(None);
        };
        let Some((matcher_rel, matcher_ty)) = self.adt_field_by_name(si_ty, "matcher")? else {
            return Ok(None);
        };
        let Some((allow_rel, _)) = self.adt_field_by_name(si_ty, "allow_trailing_empty")? else {
            return Ok(None);
        };
        let Some((fin_rel, _)) = self.adt_field_by_name(si_ty, "finished")? else {
            return Ok(None);
        };
        if self.world.tys.kind(matcher_ty) != K::Adt
            || self.world.path_small(self.world.tys.a(matcher_ty)) != "core::str::pattern::CharSearcher"
        {
            return Ok(None);
        }
        let Some((hs_rel, _)) = self.adt_field_by_name(matcher_ty, "haystack")? else {
            return Ok(None);
        };
        let Some((fg_rel, _)) = self.adt_field_by_name(matcher_ty, "finger")? else {
            return Ok(None);
        };
        let Some((fb_rel, _)) = self.adt_field_by_name(matcher_ty, "finger_back")? else {
            return Ok(None);
        };
        let Some((nd_rel, _)) = self.adt_field_by_name(matcher_ty, "needle")? else {
            return Ok(None);
        };
        let Some((us_rel, _)) = self.adt_field_by_name(matcher_ty, "utf8_size")? else {
            return Ok(None);
        };
        let Some((ue_rel, _)) = self.adt_field_by_name(matcher_ty, "utf8_encoded")? else {
            return Ok(None);
        };
        let m_off = si_off + matcher_rel;
        Ok(Some(StrSplitCharIterOffsets {
            start_off: si_off + start_rel,
            end_off: si_off + end_rel,
            allow_trailing_off: si_off + allow_rel,
            finished_off: si_off + fin_rel,
            haystack_off: m_off + hs_rel,
            finger_off: m_off + fg_rel,
            finger_back_off: m_off + fb_rel,
            needle_off: m_off + nd_rel,
            utf8_size_off: m_off + us_rel,
            utf8_encoded_off: m_off + ue_rel,
        }))
    }

    pub(super) fn str_lines_iter_offsets(&mut self, ty: Ty) -> R<Option<StrSplitCharIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "core::str::iter::Lines" {
            return Ok(None);
        }
        self.world.load_adt(adt);
        let (lay, ftys) = self.field_layout(ty, NONE)?;
        if ftys.len() != 1 {
            return Ok(None);
        }
        let map_off = lay.offsets[0];
        let map_ty = ftys[0];
        let Some((iter_rel, split_inc_ty)) = self.adt_field_by_name(map_ty, "iter")? else {
            return Ok(None);
        };
        if self.world.tys.kind(split_inc_ty) != K::Adt {
            return Ok(None);
        }
        self.world.load_adt(self.world.tys.a(split_inc_ty));
        let (si_wrap_lay, si_wrap_ftys) = self.field_layout(split_inc_ty, NONE)?;
        if si_wrap_ftys.len() != 1 {
            return Ok(None);
        }
        let si_off = map_off + iter_rel + si_wrap_lay.offsets[0];
        let si_ty = si_wrap_ftys[0];
        let Some((start_rel, _)) = self.adt_field_by_name(si_ty, "start")? else {
            return Ok(None);
        };
        let Some((end_rel, _)) = self.adt_field_by_name(si_ty, "end")? else {
            return Ok(None);
        };
        let Some((matcher_rel, matcher_ty)) = self.adt_field_by_name(si_ty, "matcher")? else {
            return Ok(None);
        };
        let Some((allow_rel, _)) = self.adt_field_by_name(si_ty, "allow_trailing_empty")? else {
            return Ok(None);
        };
        let Some((fin_rel, _)) = self.adt_field_by_name(si_ty, "finished")? else {
            return Ok(None);
        };
        if self.world.tys.kind(matcher_ty) != K::Adt
            || self.world.path_small(self.world.tys.a(matcher_ty)) != "core::str::pattern::CharSearcher"
        {
            return Ok(None);
        }
        let Some((hs_rel, _)) = self.adt_field_by_name(matcher_ty, "haystack")? else {
            return Ok(None);
        };
        let Some((fg_rel, _)) = self.adt_field_by_name(matcher_ty, "finger")? else {
            return Ok(None);
        };
        let Some((fb_rel, _)) = self.adt_field_by_name(matcher_ty, "finger_back")? else {
            return Ok(None);
        };
        let Some((nd_rel, _)) = self.adt_field_by_name(matcher_ty, "needle")? else {
            return Ok(None);
        };
        let Some((us_rel, _)) = self.adt_field_by_name(matcher_ty, "utf8_size")? else {
            return Ok(None);
        };
        let Some((ue_rel, _)) = self.adt_field_by_name(matcher_ty, "utf8_encoded")? else {
            return Ok(None);
        };
        let m_off = si_off + matcher_rel;
        Ok(Some(StrSplitCharIterOffsets {
            start_off: si_off + start_rel,
            end_off: si_off + end_rel,
            allow_trailing_off: si_off + allow_rel,
            finished_off: si_off + fin_rel,
            haystack_off: m_off + hs_rel,
            finger_off: m_off + fg_rel,
            finger_back_off: m_off + fb_rel,
            needle_off: m_off + nd_rel,
            utf8_size_off: m_off + us_rel,
            utf8_encoded_off: m_off + ue_rel,
        }))
    }

    pub(super) fn repeat_n_iter_offsets(&mut self, ty: Ty) -> R<Option<RepeatNIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "core::iter::sources::repeat_n::RepeatN" {
            return Ok(None);
        }
        let Some((inner_off, opt_ty)) = self.adt_field_by_name(ty, "inner")? else {
            return Ok(None);
        };
        if self.world.tys.kind(opt_ty) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(opt_ty)) {
            return Ok(None);
        }
        let Some(&inner_ty) = self.world.tys.args_of(opt_ty).last() else {
            return Ok(None);
        };
        let Some((count_off, _)) = self.adt_field_by_name(inner_ty, "count")? else {
            return Ok(None);
        };
        let Some((elem_off, elem_ty)) = self.adt_field_by_name(inner_ty, "element")? else {
            return Ok(None);
        };
        Ok(Some(RepeatNIterOffsets {
            inner_off,
            opt_ty,
            inner_ty,
            count_off,
            elem_off,
            elem_ty,
        }))
    }

    pub(super) fn peekable_iter_offsets(&mut self, ty: Ty) -> R<Option<PeekableIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "core::iter::adapters::peekable::Peekable" {
            return Ok(None);
        }
        let Some((iter_off, iter_ty)) = self.adt_field_by_name(ty, "iter")? else {
            return Ok(None);
        };
        let Some((peeked_off, peeked_ty)) = self.adt_field_by_name(ty, "peeked")? else {
            return Ok(None);
        };
        let Some(opt_def) = self.world.prelude_def("Option", true) else {
            return Ok(None);
        };
        if self.world.tys.kind(peeked_ty) != K::Adt || self.world.tys.a(peeked_ty) != opt_def {
            return Ok(None);
        }
        let Some(&inner_opt_ty) = self.world.tys.args_of(peeked_ty).last() else {
            return Ok(None);
        };
        if self.world.tys.kind(inner_opt_ty) != K::Adt || self.world.tys.a(inner_opt_ty) != opt_def {
            return Ok(None);
        }
        let Some(&item_ty) = self.world.tys.args_of(inner_opt_ty).last() else {
            return Ok(None);
        };
        Ok(Some(PeekableIterOffsets {
            iter_off,
            iter_ty,
            peeked_off,
            peeked_ty,
            inner_opt_ty,
            item_ty,
        }))
    }

    pub(super) fn chunks_iter_offsets(&mut self, ty: Ty) -> R<Option<ChunksIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        let (is_mut, is_rev) = match p.as_str() {
            "core::slice::iter::Chunks" | "core::slice::iter::ChunksExact" => (false, false),
            "core::slice::iter::ChunksMut" | "core::slice::iter::ChunksExactMut" => (true, false),
            "core::slice::iter::RChunks" | "core::slice::iter::RChunksExact" => (false, true),
            "core::slice::iter::RChunksMut" | "core::slice::iter::RChunksExactMut" => (true, true),
            _ => return Ok(None),
        };
        let Some((v_off, v_ty)) = self.adt_field_by_name(ty, "v")? else {
            return Ok(None);
        };
        let Some((cs_off, _)) = self.adt_field_by_name(ty, "chunk_size")? else {
            return Ok(None);
        };
        let vk = self.world.tys.kind(v_ty);
        if !(vk.is_ref() || vk.is_ptr()) {
            return Ok(None);
        }
        let sl = self.world.tys.inner(v_ty);
        if self.world.tys.kind(sl) != K::Slice {
            return Ok(None);
        }
        let elem_ty = self.world.tys.inner(sl);
        let item_ty = self.world.tys.reference(sl, is_mut);
        Ok(Some(ChunksIterOffsets {
            v_off,
            item_ty,
            cs_off,
            elem_ty,
            is_rev,
        }))
    }

    pub(super) fn windows_iter_offsets(&mut self, ty: Ty) -> R<Option<WindowsIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "core::slice::iter::Windows" {
            return Ok(None);
        }
        let Some((v_off, v_ty)) = self.adt_field_by_name(ty, "v")? else {
            return Ok(None);
        };
        let Some((size_off, _)) = self.adt_field_by_name(ty, "size")? else {
            return Ok(None);
        };
        let vk = self.world.tys.kind(v_ty);
        if !(vk.is_ref() || vk.is_ptr()) {
            return Ok(None);
        }
        let sl = self.world.tys.inner(v_ty);
        if self.world.tys.kind(sl) != K::Slice {
            return Ok(None);
        }
        let elem_ty = self.world.tys.inner(sl);
        let item_ty = self.world.tys.reference(sl, false);
        Ok(Some(WindowsIterOffsets {
            v_off,
            item_ty,
            size_off,
            elem_ty,
        }))
    }

    pub(super) fn splice_iter_offsets(&mut self, ty: Ty) -> R<Option<SpliceOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "alloc::vec::splice::Splice" {
            return Ok(None);
        }
        let Some((drain_off, drain_ty)) = self.adt_field_by_name(ty, "drain")? else {
            return Ok(None);
        };
        let Some((replace_off, replace_ty)) = self.adt_field_by_name(ty, "replace_with")? else {
            return Ok(None);
        };
        let Some(drain) = self.drain_iter_offsets(drain_ty)? else {
            return Ok(None);
        };
        Ok(Some(SpliceOffsets {
            drain_off,
            drain_ty,
            drain,
            replace_off,
            replace_ty,
        }))
    }

    fn remaining_chars_offsets(&mut self, ty: Ty) -> R<Option<CharsIterOffsets>> {
        if let Some((_, base, _, ch)) = self.char_indices_iter_offsets(ty)? {
            return Ok(Some(CharsIterOffsets {
                ptr_off: base + ch.ptr_off,
                end_off: base + ch.end_off,
            }));
        }
        self.chars_iter_offsets(ty)
    }

    pub(super) fn chars_iter_offsets(&mut self, ty: Ty) -> R<Option<CharsIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "core::str::iter::Chars" {
            return Ok(None);
        }
        let Some((it_off, it_ty)) = self.adt_field_by_name(ty, "iter")? else {
            return Ok(None);
        };
        let Some((ptr_rel, end_rel, elem_ty, _)) = self.slice_iter_offsets(it_ty)? else {
            return Ok(None);
        };
        if elem_ty != Tys::U8 {
            return Ok(None);
        }
        Ok(Some(CharsIterOffsets {
            ptr_off: it_off + ptr_rel,
            end_off: it_off + end_rel,
        }))
    }

    pub(super) fn str_split_whitespace_iter_offsets(&mut self, ty: Ty) -> R<Option<SplitWhitespaceIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "core::str::iter::SplitWhitespace" {
            return Ok(None);
        }
        let Some((f_off, filter_ty)) = self.adt_field_by_name(ty, "inner")? else {
            return Ok(None);
        };
        let Some((sp_rel, split_ty)) = self.adt_field_by_name(filter_ty, "iter")? else {
            return Ok(None);
        };
        let Some((s0_rel, internal_ty)) = self.adt_field_by_name(split_ty, "0")? else {
            return Ok(None);
        };
        let si_off = f_off + sp_rel + s0_rel;
        let Some((start_rel, _)) = self.adt_field_by_name(internal_ty, "start")? else {
            return Ok(None);
        };
        let Some((end_rel, _)) = self.adt_field_by_name(internal_ty, "end")? else {
            return Ok(None);
        };
        let Some((allow_rel, _)) = self.adt_field_by_name(internal_ty, "allow_trailing_empty")? else {
            return Ok(None);
        };
        let Some((fin_rel, _)) = self.adt_field_by_name(internal_ty, "finished")? else {
            return Ok(None);
        };
        let Some((m_rel, pred_ty)) = self.adt_field_by_name(internal_ty, "matcher")? else {
            return Ok(None);
        };
        let Some((m0_rel, multi_ty)) = self.adt_field_by_name(pred_ty, "0")? else {
            return Ok(None);
        };
        let multi_off = si_off + m_rel + m0_rel;
        let Some((hs_rel, _)) = self.adt_field_by_name(multi_ty, "haystack")? else {
            return Ok(None);
        };
        let Some((ci_rel, ci_ty)) = self.adt_field_by_name(multi_ty, "char_indices")? else {
            return Ok(None);
        };
        let ci_off = multi_off + ci_rel;
        let Some((fo_rel, _)) = self.adt_field_by_name(ci_ty, "front_offset")? else {
            return Ok(None);
        };
        let Some((ch_rel, chars_ty)) = self.adt_field_by_name(ci_ty, "iter")? else {
            return Ok(None);
        };
        let Some((it_rel, slice_it_ty)) = self.adt_field_by_name(chars_ty, "iter")? else {
            return Ok(None);
        };
        let Some((ptr_rel, _)) = self.adt_field_by_name(slice_it_ty, "ptr")? else {
            return Ok(None);
        };
        let Some((cend_rel, _)) = self.adt_field_by_name(slice_it_ty, "end_or_len")? else {
            return Ok(None);
        };
        Ok(Some(SplitWhitespaceIterOffsets {
            start_off: si_off + start_rel,
            end_off: si_off + end_rel,
            allow_trailing_off: si_off + allow_rel,
            finished_off: si_off + fin_rel,
            haystack_off: multi_off + hs_rel,
            front_off: ci_off + fo_rel,
            chars_ptr_off: ci_off + ch_rel + it_rel + ptr_rel,
            chars_end_off: ci_off + ch_rel + it_rel + cend_rel,
        }))
    }

    pub(super) fn char_indices_iter_offsets(&mut self, ty: Ty) -> R<Option<(u64, u64, Ty, CharsIterOffsets)>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "core::str::iter::CharIndices" {
            return Ok(None);
        }
        let Some((fo_off, _)) = self.adt_field_by_name(ty, "front_offset")? else {
            return Ok(None);
        };
        let Some((it_off, it_ty)) = self.adt_field_by_name(ty, "iter")? else {
            return Ok(None);
        };
        let Some(ch) = self.chars_iter_offsets(it_ty)? else {
            return Ok(None);
        };
        Ok(Some((fo_off, it_off, it_ty, ch)))
    }

    pub(super) fn concrete_iter_method(&mut self, ty: Ty, trait_path: &str, method_name: &str) -> Option<(u32, Ty, Ty)> {
        let trait_def = if method_name == "next" {
            self.world.prelude_def("Iterator", true).or_else(|| self.world.path_def(trait_path))
        } else {
            self.world
                .path_def("core::iter::DoubleEndedIterator")
                .or_else(|| self.world.path_def(trait_path))
        }?;
        let method_def = self.world.trait_method(trait_def, method_name)?;
        let (impl_fn, rlist) = self.world.resolve_trait_call(method_def, &[ty])?;
        let rargs = self.world.tys.tuple(&rlist);
        if self.world.ext.def_src.contains_key(&impl_fn)
            && !(self.ctx.allow_cold_mono && self.world.def_node[impl_fn as usize] != NONE)
            && self.world.ext_mono(impl_fn, rargs).is_none()
        {
            return None;
        }
        let raw_sig = if self.world.ext.def_src.contains_key(&impl_fn) {
            self.world.ext_def_ty(impl_fn)
        } else {
            self.world.def_ty[impl_fn as usize]
        };
        if raw_sig.is_none() || raw_sig == Tys::ERROR {
            return None;
        }
        let subst_sig = self.world.subst_ty(raw_sig, &rlist);
        let subst_sig = self.world.normalize_deep(subst_sig);
        if self.world.tys.kind(subst_sig) != K::FnPtr {
            return None;
        }
        let sig_args = self.world.tys.args_of(subst_sig);
        let opt_ret = *sig_args.last()?;
        let opt_def = self.world.prelude_def("Option", true)?;
        if self.world.tys.kind(opt_ret) != K::Adt || self.world.tys.a(opt_ret) != opt_def || self.world.tys.args_of(opt_ret).len() != 1 {
            return None;
        }
        let item_ty = self.world.tys.arg(opt_ret, 0);
        if self.world.tys.has_param(item_ty) {
            return None;
        }
        Some((impl_fn, rargs, item_ty))
    }

    fn emit_str_split_char_back(
        &mut self,
        iter_addr: Value,
        sp: StrSplitCharIterOffsets,
        ret_ty: Ty,
        some_v: u32,
        none_v: u32,
    ) -> R<Option<V>> {
        let dest = self.dest(ret_ty)?;
        let zero8 = self.b.iconst(Type::I8, 0);
        let one8 = self.b.iconst(Type::I8, 1);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let finished = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, sp.finished_off as i32);
        let is_fin = self.b.icmp(IntCC::Ne, finished, zero8);
        let search_init = self.b.create_block();
        let scan_hdr = self.b.create_block();
        let cmp_hdr = self.b.create_block();
        let cmp_body = self.b.create_block();
        let cmp_step = self.b.create_block();
        let scan_step = self.b.create_block();
        let dec_bb = self.b.create_block();
        let match_bb = self.b.create_block();
        let end_bb = self.b.create_block();
        let none_bb = self.b.create_block();
        let join = self.b.create_block();
        self.b.brif(is_fin, none_bb, &[], search_init, &[]);

        self.b.switch_to_block(search_init);
        let hs_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, sp.haystack_off as i32);
        let start = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.start_off as i32);
        let end = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.end_off as i32);
        let u8_sz_b = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, sp.utf8_size_off as i32);
        let u8_sz = self.b.cast(CastOp::Zext, Type::I64, u8_sz_b);
        let enc_ptr = self.ptr_add(iter_addr, sp.utf8_encoded_off);
        let rem = self.b.binary(BinaryOp::Isub, end, start);
        let fits = self.b.icmp(IntCC::Uge, rem, u8_sz);
        let f_var = self.b.declare_var(Type::I64);
        let init_f = self.b.binary(BinaryOp::Isub, end, u8_sz);
        self.b.def_var(f_var, init_f);
        self.b.brif(fits, scan_hdr, &[], end_bb, &[]);

        self.b.switch_to_block(scan_hdr);
        let cur_f = self.b.use_var(f_var);
        let k_var = self.b.declare_var(Type::I64);
        self.b.def_var(k_var, zero64);
        self.b.jump(cmp_hdr, &[]);

        self.b.switch_to_block(cmp_hdr);
        let k = self.b.use_var(k_var);
        let k_more = self.b.icmp(IntCC::Ult, k, u8_sz);
        self.b.brif(k_more, cmp_body, &[], match_bb, &[]);

        self.b.switch_to_block(cmp_body);
        let fk = self.b.binary(BinaryOp::Iadd, cur_f, k);
        let fk_p = self.b.cast(CastOp::Bitcast, Type::Ptr, fk);
        let h_addr = self.b.binary(BinaryOp::Iadd, hs_ptr, fk_p);
        let h_byte = self.b.load(Type::I8, MemFlags::aligned(1), h_addr, 0);
        let kp = self.b.cast(CastOp::Bitcast, Type::Ptr, k);
        let e_addr = self.b.binary(BinaryOp::Iadd, enc_ptr, kp);
        let e_byte = self.b.load(Type::I8, MemFlags::aligned(1), e_addr, 0);
        let eq = self.b.icmp(IntCC::Eq, h_byte, e_byte);
        self.b.brif(eq, cmp_step, &[], scan_step, &[]);

        self.b.switch_to_block(cmp_step);
        let nk = self.b.binary(BinaryOp::Iadd, k, one64);
        self.b.def_var(k_var, nk);
        self.b.jump(cmp_hdr, &[]);

        self.b.switch_to_block(scan_step);
        let at_start = self.b.icmp(IntCC::Ule, cur_f, start);
        self.b.brif(at_start, end_bb, &[], dec_bb, &[]);

        self.b.switch_to_block(dec_bb);
        let pf = self.b.binary(BinaryOp::Isub, cur_f, one64);
        self.b.def_var(f_var, pf);
        self.b.jump(scan_hdr, &[]);

        self.b.switch_to_block(match_bb);
        self.b.store(MemFlags::aligned(8), cur_f, iter_addr, sp.end_off as i32);
        self.b.store(MemFlags::aligned(8), cur_f, iter_addr, sp.finger_back_off as i32);
        let seg_start = self.b.binary(BinaryOp::Iadd, cur_f, u8_sz);
        let sp_p = self.b.cast(CastOp::Bitcast, Type::Ptr, seg_start);
        let slice_ptr = self.b.binary(BinaryOp::Iadd, hs_ptr, sp_p);
        let slice_len = self.b.binary(BinaryOp::Isub, end, seg_start);
        let sval = self.construct(ret_ty, some_v, &[V::Pair(slice_ptr, slice_len)])?;
        if let Some(d) = dest {
            self.store(d, sval, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(end_bb);
        self.b.store(MemFlags::aligned(1), one8, iter_addr, sp.finished_off as i32);
        let sp_p = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
        let tail_ptr = self.b.binary(BinaryOp::Iadd, hs_ptr, sp_p);
        let tail_len = self.b.binary(BinaryOp::Isub, end, start);
        let tval = self.construct(ret_ty, some_v, &[V::Pair(tail_ptr, tail_len)])?;
        if let Some(d) = dest {
            self.store(d, tval, ret_ty)?;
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

    fn emit_slice_split_step(
        &mut self,
        iter_addr: Value,
        iter_ty: Ty,
        ret_ty: Ty,
        (some_v, none_v): (u32, u32),
        back: bool,
        expr: u32,
    ) -> R<Option<V>> {
        if let Some((v_off, v_ty, pred_off, pred_ty, fin_off, inclusive)) = self.slice_split_iter_offsets(iter_ty)?
            && self.world.tys.args_of(ret_ty) == [v_ty]
            && matches!(self.world.tys.kind(pred_ty), K::Closure | K::FnPtr | K::FnDef)
        {
            let reverse = back != self.world.path_eq(self.world.tys.a(iter_ty), "core::slice::iter::RSplit");
            let slice_inner = self.world.tys.inner(v_ty);
            let elem_ty = self.world.tys.inner(slice_inner);
            let elem_ref_ty = self.world.tys.reference(elem_ty, false);
            let elem_lay = self.lay(elem_ty)?;
            let v_addr = self.ptr_add(iter_addr, v_off);
            let pred_addr = self.ptr_add(iter_addr, pred_off);
            let fin = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, fin_off as i32);
            let dest = self.dest(ret_ty)?;
            let none_bb = self.b.create_block();
            let scan_init = self.b.create_block();
            let scan_hdr = self.b.create_block();
            let scan_body = self.b.create_block();
            let found_bb = self.b.create_block();
            let last_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(fin, none_bb, &[], scan_init, &[]);

            self.b.switch_to_block(none_bb);
            let nv = self.construct(ret_ty, none_v, &[])?;
            if let Some(d) = dest {
                self.store(d, nv, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(scan_init);
            let cur_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), v_addr, 0);
            let cur_len = self.b.load(Type::I64, MemFlags::aligned(8), v_addr, 8);
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let idx_var = self.b.declare_var(Type::I64);
            self.b.def_var(idx_var, zero64);
            self.b.jump(scan_hdr, &[]);

            self.b.switch_to_block(scan_hdr);
            let idx = self.b.use_var(idx_var);
            let more = self.b.icmp(IntCC::Ult, idx, cur_len);
            self.b.brif(more, scan_body, &[], last_bb, &[]);

            self.b.switch_to_block(scan_body);
            let index = if reverse {
                let remaining = self.b.binary(BinaryOp::Isub, cur_len, idx);
                self.b.binary(BinaryOp::Isub, remaining, one64)
            } else {
                idx
            };
            let elem_ptr = if elem_lay.size == 0 {
                cur_ptr
            } else {
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let byte_off = self.b.binary(BinaryOp::Imul, index, es);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, byte_off);
                self.b.binary(BinaryOp::Iadd, cur_ptr, off_p)
            };
            let arg = (V::Scalar(elem_ptr), elem_ref_ty);
            let hit_v = match self.world.tys.kind(pred_ty) {
                K::Closure => self.call_closure_place(Place::Mem(pred_addr, None), pred_ty, &[arg], expr)?,
                K::FnPtr => {
                    let fv = self.read(Place::Mem(pred_addr, None), pred_ty)?;
                    self.call_fn_ptr_values(fv, pred_ty, &[arg], Tys::BOOL, expr)?
                }
                K::FnDef => {
                    let fdef = self.world.tys.a(pred_ty);
                    let fargs = self.world.tys.args_small(pred_ty);
                    if let Some(v) = self.try_lower_std_call(fdef, &[arg], Tys::BOOL, expr)? {
                        v
                    } else {
                        let fargs_ty = self.world.tys.tuple(&fargs);
                        let abi = self.abi_for(fdef, fargs_ty, expr)?;
                        self.call_args(&abi, &[arg], Tys::BOOL)?
                    }
                }
                _ => unreachable!(),
            };
            let step_bb = self.b.create_block();
            if !self.dead() {
                let hit = self.scalar(hit_v, Tys::BOOL)?;
                self.b.brif(hit, found_bb, &[], step_bb, &[]);
            }
            self.b.switch_to_block(step_bb);
            let next_i = self.b.binary(BinaryOp::Iadd, idx, one64);
            self.b.def_var(idx_var, next_i);
            self.b.jump(scan_hdr, &[]);

            self.b.switch_to_block(found_bb);
            let after_i = self.b.binary(BinaryOp::Iadd, index, one64);
            let rem_len = self.b.binary(BinaryOp::Isub, cur_len, after_i);
            let next_ptr = if elem_lay.size == 0 {
                cur_ptr
            } else {
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let byte_off = self.b.binary(BinaryOp::Imul, after_i, es);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, byte_off);
                self.b.binary(BinaryOp::Iadd, cur_ptr, off_p)
            };
            let (emit_ptr, emit_len) = if reverse {
                self.b.store(MemFlags::aligned(8), index, v_addr, 8);
                (next_ptr, rem_len)
            } else {
                self.b.store(MemFlags::aligned(8), next_ptr, v_addr, 0);
                self.b.store(MemFlags::aligned(8), rem_len, v_addr, 8);
                (cur_ptr, if inclusive { after_i } else { index })
            };
            if inclusive {
                let rem_zero = self.b.icmp(IntCC::Eq, rem_len, zero64);
                let one8 = self.b.iconst(Type::I8, 1);
                let z8 = self.b.iconst(Type::I8, 0);
                let fin_next = self.b.select(rem_zero, one8, z8);
                self.b.store(MemFlags::aligned(1), fin_next, iter_addr, fin_off as i32);
            }
            let sv = self.construct(ret_ty, some_v, &[V::Pair(emit_ptr, emit_len)])?;
            if let Some(d) = dest {
                self.store(d, sv, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(last_bb);
            let one8 = self.b.iconst(Type::I8, 1);
            self.b.store(MemFlags::aligned(1), one8, iter_addr, fin_off as i32);
            self.b.store(MemFlags::aligned(8), zero64, v_addr, 8);
            let lv = self.construct(ret_ty, some_v, &[V::Pair(cur_ptr, cur_len)])?;
            if let Some(d) = dest {
                self.store(d, lv, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }
        Ok(None)
    }

    pub(super) fn can_emit_iter_next_back_extra(&mut self, ty: Ty) -> R<bool> {
        if self.world.tys.kind(ty) == K::RefMut {
            let inner = self.world.tys.inner(ty);
            if inner != ty {
                return self.can_emit_iter_next_back(inner);
            }
        }
        Ok(self.empty_iter_item(ty).is_some()
            || self
                .slice_split_iter_offsets(ty)?
                .is_some_and(|(_, _, _, _, _, inclusive)| !inclusive)
            || self.repeat_element(ty)?.is_some()
            || self.repeat_n_iter_offsets(ty)?.is_some()
            || self.chars_iter_offsets(ty)?.is_some()
            || self.str_bytes_iter_offsets(ty)?.is_some()
            || self.char_indices_iter_offsets(ty)?.is_some()
            || self.chunks_iter_offsets(ty)?.is_some()
            || self.chunk_by_offsets(ty)?.is_some()
            || self.windows_iter_offsets(ty)?.is_some()
            || self.vec_deque_drain_offsets(ty)?.is_some()
            || self.drain_iter_offsets(ty)?.is_some()
            || self.splice_iter_offsets(ty)?.is_some()
            || self.str_lines_iter_offsets(ty)?.is_some()
            || self.str_split_char_iter_offsets(ty)?.is_some()
            || self.vec_deque_iter_offsets(ty)?.is_some()
            || self.btree_iter_layout(ty)?.is_some()
            || self.btree_range_layout(ty)?.is_some()
            || self.can_emit_skip_enumerate_back(ty)?
            || self
                .concrete_iter_method(ty, "core::iter::traits::double_ended::DoubleEndedIterator", "next_back")
                .is_some())
    }

    fn emit_deque_drain_step(
        &mut self,
        iter_addr: Value,
        iter_ty: Ty,
        ret_ty: Ty,
        (some_v, none_v): (u32, u32),
        back: bool,
    ) -> R<Option<V>> {
        if let Some((dq_off, idx_off, rem_off, dq_ty)) = self.vec_deque_drain_offsets(iter_ty)?
            && let Some((head_off, _, ptr_off, cap_off, elem_ty)) = self.vec_deque_field_offsets(dq_ty)?
            && self.world.tys.args_of(ret_ty) == [elem_ty]
        {
            let elem_lay = self.lay(elem_ty)?;
            let rem = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, rem_off as i32);
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let has = self.b.icmp(IntCC::Ne, rem, zero64);
            let dest = self.dest(ret_ty)?;
            let some_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(has, some_bb, &[], none_bb, &[]);
            self.b.switch_to_block(some_bb);
            let idx = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, idx_off as i32);
            let nrem = self.b.binary(BinaryOp::Isub, rem, one64);
            let logical = if back {
                self.b.binary(BinaryOp::Iadd, idx, nrem)
            } else {
                let nidx = self.b.binary(BinaryOp::Iadd, idx, one64);
                self.b.store(MemFlags::aligned(8), nidx, iter_addr, idx_off as i32);
                idx
            };
            let dq_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, dq_off as i32);
            let head = self.b.load(Type::I64, MemFlags::aligned(8), dq_ptr, head_off as i32);
            let cap = self.b.load(Type::I64, MemFlags::aligned(8), dq_ptr, cap_off as i32);
            let buf = self.b.load(Type::Ptr, MemFlags::aligned(8), dq_ptr, ptr_off as i32);
            let elem_v = if elem_lay.size == 0 {
                V::Zst
            } else {
                let phys = self.deque_index(head, logical, cap);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let off = self.b.binary(BinaryOp::Imul, phys, es);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                let ep = self.b.binary(BinaryOp::Iadd, buf, off_p);
                self.read(Place::Mem(ep, None), elem_ty)?
            };
            self.b.store(MemFlags::aligned(8), nrem, iter_addr, rem_off as i32);
            let sv = self.construct(ret_ty, some_v, &[elem_v])?;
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
        Ok(None)
    }

    pub(super) fn emit_iter_next_back_extra(&mut self, iter_addr: Value, iter_ty: Ty, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let Some(opt_def) = self.world.prelude_def("Option", true) else {
            return Ok(None);
        };
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.tys.a(ret_ty) != opt_def {
            return Ok(None);
        }
        let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
            return Ok(None);
        };
        let Some(none_v) = self.adt_variant_by_name(opt_def, "None") else {
            return Ok(None);
        };
        if self.vec_deque_drain_offsets(iter_ty)?.is_some() {
            return self.emit_deque_drain_step(iter_addr, iter_ty, ret_ty, (some_v, none_v), true);
        }
        if self
            .slice_split_iter_offsets(iter_ty)?
            .is_some_and(|(_, _, _, _, _, inclusive)| !inclusive)
        {
            return self.emit_slice_split_step(iter_addr, iter_ty, ret_ty, (some_v, none_v), true, expr);
        }
        if self.empty_iter_item(iter_ty).is_some() {
            return self.construct(ret_ty, none_v, &[]).map(Some);
        }
        if self.world.tys.kind(iter_ty) == K::RefMut {
            let inner = self.world.tys.inner(iter_ty);
            if inner != iter_ty {
                let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, 0);
                return self.emit_iter_next_back(inner_ptr, inner, ret_ty, expr);
            }
        }
        if let Some(chunk) = self.chunk_by_offsets(iter_ty)? {
            return self.emit_chunk_by(iter_addr, chunk, ret_ty, (some_v, none_v), true, expr);
        }
        if self.can_emit_skip_enumerate_back(iter_ty)? {
            return self.emit_skip_enumerate_next_back(iter_addr, iter_ty, ret_ty, expr);
        }
        if self.empty_iter_item(iter_ty).is_some() {
            return self.construct(ret_ty, none_v, &[]).map(Some);
        }
        if self.repeat_element(iter_ty)?.is_some() || self.repeat_n_iter_offsets(iter_ty)?.is_some() {
            return self.emit_iter_next_extra(iter_addr, iter_ty, ret_ty, some_v, none_v, expr);
        }
        if let Some(sp) = self.str_split_char_iter_offsets(iter_ty)? {
            return self.emit_str_split_char_back(iter_addr, sp, ret_ty, some_v, none_v);
        }
        if let Some(b) = self.str_bytes_iter_offsets(iter_ty)? {
            let sub = self.ptr_add(iter_addr, b.inner_off);
            return self.emit_iter_next_back(sub, b.inner_ty, ret_ty, expr);
        }
        if let Some(c) = self.copied_iter_offsets(iter_ty)? {
            let ref_ty = self.world.tys.reference(c.elem_ty, false);
            let inner_opt_ty = self.world.tys.adt(opt_def, &[ref_ty]);
            let inner_addr = self.ptr_add(iter_addr, c.it_off);
            if let Some(inner_opt) = self.emit_iter_next_back(inner_addr, c.it_ty, inner_opt_ty, expr)? {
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
                    let elem_v = self.read(Place::Mem(elem_ptr, None), c.elem_ty)?;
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
        }
        if let Some(ch) = self.chars_iter_offsets(iter_ty)? {
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, ch.ptr_off as i32);
            let end = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, ch.end_off as i32);
            let empty = self.b.icmp(IntCC::Eq, ptr, end);
            let dest = self.dest(ret_ty)?;
            let some_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(empty, none_bb, &[], some_bb, &[]);
            self.b.switch_to_block(some_bb);
            let ptr_i = self.b.cast(CastOp::Bitcast, Type::I64, ptr);
            let end_i = self.b.cast(CastOp::Bitcast, Type::I64, end);
            let len = self.b.binary(BinaryOp::Isub, end_i, ptr_i);
            let (new_len, ch_val) = self.emit_decode_utf8_char_back(ptr, len);
            let new_len_p = self.b.cast(CastOp::Bitcast, Type::Ptr, new_len);
            let new_end = self.b.binary(BinaryOp::Iadd, ptr, new_len_p);
            self.b.store(MemFlags::aligned(8), new_end, iter_addr, ch.end_off as i32);
            let sv = self.construct(ret_ty, some_v, &[V::Scalar(ch_val)])?;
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
        if let Some((fo_off, it_off, _it_ty, ch)) = self.char_indices_iter_offsets(iter_ty)? {
            let fo = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, fo_off as i32);
            let ptr = self
                .b
                .load(Type::Ptr, MemFlags::aligned(8), iter_addr, (it_off + ch.ptr_off) as i32);
            let end = self
                .b
                .load(Type::Ptr, MemFlags::aligned(8), iter_addr, (it_off + ch.end_off) as i32);
            let empty = self.b.icmp(IntCC::Eq, ptr, end);
            let dest = self.dest(ret_ty)?;
            let some_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(empty, none_bb, &[], some_bb, &[]);
            self.b.switch_to_block(some_bb);
            let ptr_i = self.b.cast(CastOp::Bitcast, Type::I64, ptr);
            let end_i = self.b.cast(CastOp::Bitcast, Type::I64, end);
            let len = self.b.binary(BinaryOp::Isub, end_i, ptr_i);
            let (new_len, ch_val) = self.emit_decode_utf8_char_back(ptr, len);
            let new_len_p = self.b.cast(CastOp::Bitcast, Type::Ptr, new_len);
            let new_end = self.b.binary(BinaryOp::Iadd, ptr, new_len_p);
            self.b.store(MemFlags::aligned(8), new_end, iter_addr, (it_off + ch.end_off) as i32);
            let idx = self.b.binary(BinaryOp::Iadd, fo, new_len);
            let tup_ty = self.world.tys.arg(ret_ty, 0);
            let tup_lay = self.lay(tup_ty)?;
            let tslot = self.slot(tup_lay.size, tup_lay.align)?;
            let t0 = self.ptr_add(tslot, tup_lay.offsets[0]);
            self.store(Place::Mem(t0, None), V::Scalar(idx), Tys::USIZE)?;
            let t1 = self.ptr_add(tslot, tup_lay.offsets[1]);
            self.store(Place::Mem(t1, None), V::Scalar(ch_val), Tys::CHAR)?;
            let tv = self.read(Place::Mem(tslot, None), tup_ty)?;
            let sv = self.construct(ret_ty, some_v, &[tv])?;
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
        if let Some(sp) = self.str_lines_iter_offsets(iter_ty)? {
            let dest = self.dest(ret_ty)?;
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            let one64 = self.b.iconst(Type::I64, 1);
            let nl8 = self.b.iconst(Type::I8, b'\n' as u128);
            let cr8 = self.b.iconst(Type::I8, b'\r' as u128);

            let finished = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, sp.finished_off as i32);
            let is_fin = self.b.icmp(IntCC::Ne, finished, zero8);
            let check_empty = self.b.create_block();
            let init_back = self.b.create_block();
            let scan_hdr = self.b.create_block();
            let scan_body = self.b.create_block();
            let found_nl = self.b.create_block();
            let no_nl = self.b.create_block();
            let strip_cr = self.b.create_block();
            let check_cr = self.b.create_block();
            let emit_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();

            self.b.brif(is_fin, none_bb, &[], check_empty, &[]);

            self.b.switch_to_block(check_empty);
            let hs_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, sp.haystack_off as i32);
            let start = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.start_off as i32);
            let end = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.end_off as i32);
            let empty = self.b.icmp(IntCC::Uge, start, end);
            let mark_empty = self.b.create_block();
            self.b.brif(empty, mark_empty, &[], init_back, &[]);

            self.b.switch_to_block(mark_empty);
            self.b.store(MemFlags::aligned(1), one8, iter_addr, sp.finished_off as i32);
            self.b.jump(none_bb, &[]);

            self.b.switch_to_block(init_back);
            let last_idx = self.b.binary(BinaryOp::Isub, end, one64);
            let last_p = self.b.cast(CastOp::Bitcast, Type::Ptr, last_idx);
            let last_addr = self.b.binary(BinaryOp::Iadd, hs_ptr, last_p);
            let last_b = self.b.load(Type::I8, MemFlags::aligned(1), last_addr, 0);
            let had_nl = self.b.icmp(IntCC::Eq, last_b, nl8);
            let line_end0 = self.b.select(had_nl, last_idx, end);
            let scan_var = self.b.declare_var(Type::I64);
            let line_start_var = self.b.declare_var(Type::I64);
            let line_end_var = self.b.declare_var(Type::I64);
            self.b.def_var(scan_var, line_end0);
            self.b.def_var(line_end_var, line_end0);
            self.b.jump(scan_hdr, &[]);

            self.b.switch_to_block(scan_hdr);
            let cur_s = self.b.use_var(scan_var);
            let can_step = self.b.icmp(IntCC::Ugt, cur_s, start);
            self.b.brif(can_step, scan_body, &[], no_nl, &[]);

            self.b.switch_to_block(scan_body);
            let prev_s = self.b.binary(BinaryOp::Isub, cur_s, one64);
            self.b.def_var(scan_var, prev_s);
            let prev_p = self.b.cast(CastOp::Bitcast, Type::Ptr, prev_s);
            let prev_addr = self.b.binary(BinaryOp::Iadd, hs_ptr, prev_p);
            let prev_b = self.b.load(Type::I8, MemFlags::aligned(1), prev_addr, 0);
            let is_nl = self.b.icmp(IntCC::Eq, prev_b, nl8);
            self.b.brif(is_nl, found_nl, &[], scan_hdr, &[]);

            self.b.switch_to_block(found_nl);
            let nl_pos = self.b.use_var(scan_var);
            let after_nl = self.b.binary(BinaryOp::Iadd, nl_pos, one64);
            self.b.store(MemFlags::aligned(8), after_nl, iter_addr, sp.end_off as i32);
            self.b.store(MemFlags::aligned(8), after_nl, iter_addr, sp.finger_back_off as i32);
            let done_now = self.b.icmp(IntCC::Ule, after_nl, start);
            let fin_b = self.b.select(done_now, one8, zero8);
            self.b.store(MemFlags::aligned(1), fin_b, iter_addr, sp.finished_off as i32);
            self.b.def_var(line_start_var, after_nl);
            self.b.jump(strip_cr, &[]);

            self.b.switch_to_block(no_nl);
            self.b.store(MemFlags::aligned(8), start, iter_addr, sp.end_off as i32);
            self.b.store(MemFlags::aligned(8), start, iter_addr, sp.finger_back_off as i32);
            self.b.store(MemFlags::aligned(1), one8, iter_addr, sp.finished_off as i32);
            self.b.def_var(line_start_var, start);
            self.b.jump(strip_cr, &[]);

            self.b.switch_to_block(strip_cr);
            let ls = self.b.use_var(line_start_var);
            let le = self.b.use_var(line_end_var);
            let has_ch = self.b.icmp(IntCC::Ugt, le, ls);
            let can_cr = self.b.binary(BinaryOp::Band, had_nl, has_ch);
            self.b.brif(can_cr, check_cr, &[], emit_bb, &[]);

            self.b.switch_to_block(check_cr);
            let cr_idx = self.b.binary(BinaryOp::Isub, le, one64);
            let cr_p = self.b.cast(CastOp::Bitcast, Type::Ptr, cr_idx);
            let cr_addr = self.b.binary(BinaryOp::Iadd, hs_ptr, cr_p);
            let cr_b = self.b.load(Type::I8, MemFlags::aligned(1), cr_addr, 0);
            let is_cr = self.b.icmp(IntCC::Eq, cr_b, cr8);
            let adj_le = self.b.select(is_cr, cr_idx, le);
            self.b.def_var(line_end_var, adj_le);
            self.b.jump(emit_bb, &[]);

            self.b.switch_to_block(emit_bb);
            let final_ls = self.b.use_var(line_start_var);
            let final_le = self.b.use_var(line_end_var);
            let ls_p = self.b.cast(CastOp::Bitcast, Type::Ptr, final_ls);
            let slice_ptr = self.b.binary(BinaryOp::Iadd, hs_ptr, ls_p);
            let slice_len = self.b.binary(BinaryOp::Isub, final_le, final_ls);
            let sval = self.construct(ret_ty, some_v, &[V::Pair(slice_ptr, slice_len)])?;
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
        if let Some(il) = self.btree_iter_layout(iter_ty)? {
            return self.emit_btree_iter_step(iter_addr, &il, true, ret_ty, expr);
        }
        if let Some(rl) = self.btree_range_layout(iter_ty)? {
            return self.emit_btree_range_step(iter_addr, &rl, true, ret_ty, expr);
        }
        if let Some(sp) = self.splice_iter_offsets(iter_ty)? {
            let drain_addr = self.ptr_add(iter_addr, sp.drain_off);
            return self.emit_iter_next_back_extra(drain_addr, sp.drain_ty, ret_ty, expr);
        }
        if let Some(d) = self.drain_iter_offsets(iter_ty)? {
            let ref_ty = self.world.tys.reference(d.elem_ty, false);
            let inner_opt_ty = self.world.tys.adt(opt_def, &[ref_ty]);
            let inner_addr = self.ptr_add(iter_addr, d.iter_off);
            if let Some(inner_opt) = self.emit_iter_next_back(inner_addr, d.iter_ty, inner_opt_ty, expr)? {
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
        if let Some(w) = self.windows_iter_offsets(iter_ty)? {
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, w.v_off as i32);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, (w.v_off + 8) as i32);
            let sz = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, w.size_off as i32);
            let has = self.b.icmp(IntCC::Uge, len, sz);
            let elem_lay = self.lay(w.elem_ty)?;
            let dest = self.dest(ret_ty)?;
            let some_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(has, some_bb, &[], none_bb, &[]);
            self.b.switch_to_block(some_bb);
            let start = self.b.binary(BinaryOp::Isub, len, sz);
            let one = self.b.iconst(Type::I64, 1);
            let new_len = self.b.binary(BinaryOp::Isub, len, one);
            self.b.store(MemFlags::aligned(8), new_len, iter_addr, (w.v_off + 8) as i32);
            let win_ptr = if elem_lay.size == 0 {
                ptr
            } else {
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let off = self.b.binary(BinaryOp::Imul, start, es);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                self.b.binary(BinaryOp::Iadd, ptr, off_p)
            };
            let sval = self.construct(ret_ty, some_v, &[V::Pair(win_ptr, sz)])?;
            if let Some(d) = dest {
                self.store(d, sval, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(none_bb);
            let zero = self.b.iconst(Type::I64, 0);
            self.b.store(MemFlags::aligned(8), zero, iter_addr, (w.v_off + 8) as i32);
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
        if let Some(ck) = self.chunks_iter_offsets(iter_ty)? {
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, ck.v_off as i32);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, (ck.v_off + 8) as i32);
            let cs = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, ck.cs_off as i32);
            let zero = self.b.iconst(Type::I64, 0);
            let has = self.b.icmp(IntCC::Ne, len, zero);
            let elem_lay = self.lay(ck.elem_ty)?;
            let dest = self.dest(ret_ty)?;
            let some_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(has, some_bb, &[], none_bb, &[]);
            self.b.switch_to_block(some_bb);
            let rem = self.b.binary(BinaryOp::Urem, len, cs);
            let rem_nz = self.b.icmp(IntCC::Ne, rem, zero);
            let take = self.b.select(rem_nz, rem, cs);
            let new_len = self.b.binary(BinaryOp::Isub, len, take);
            self.b.store(MemFlags::aligned(8), new_len, iter_addr, (ck.v_off + 8) as i32);
            let chunk_ptr = if elem_lay.size == 0 {
                ptr
            } else {
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let off = self.b.binary(BinaryOp::Imul, new_len, es);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                self.b.binary(BinaryOp::Iadd, ptr, off_p)
            };
            let sval = self.construct(ret_ty, some_v, &[V::Pair(chunk_ptr, take)])?;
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
        if let Some((i1_off, i1_ty, i2_off, i2_ty, _)) = self.vec_deque_iter_offsets(iter_ty)? {
            let dest = self.dest(ret_ty)?;
            let i2_addr = self.ptr_add(iter_addr, i2_off);
            let Some(v2) = self.emit_iter_next_back(i2_addr, i2_ty, ret_ty, expr)? else {
                return Ok(None);
            };
            let p2 = self.spill(v2, ret_ty)?;
            let is_some = self.variant_test(p2, ret_ty, some_v)?.unwrap_or_else(|| self.b.iconst(Type::I8, 0));
            let hit2_bb = self.b.create_block();
            let try1_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(is_some, hit2_bb, &[], try1_bb, &[]);
            self.b.switch_to_block(hit2_bb);
            if let Some(d) = dest {
                let rv = self.read(p2, ret_ty)?;
                self.store(d, rv, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(try1_bb);
            let i1_addr = self.ptr_add(iter_addr, i1_off);
            let Some(v1) = self.emit_iter_next_back(i1_addr, i1_ty, ret_ty, expr)? else {
                return Ok(None);
            };
            if let Some(d) = dest {
                self.store(d, v1, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }
        if let Some((impl_fn, rargs, _)) =
            self.concrete_iter_method(iter_ty, "core::iter::traits::double_ended::DoubleEndedIterator", "next_back")
        {
            let ref_mut_ty = self.world.tys.reference(iter_ty, true);
            let abi = self.abi_for(impl_fn, rargs, expr)?;
            return self.call_args(&abi, &[(V::Scalar(iter_addr), ref_mut_ty)], ret_ty).map(Some);
        }
        Ok(None)
    }

    pub(super) fn incoming_stream(&mut self, ty: Ty) -> Option<u32> {
        if self.world.tys.kind(ty) != K::Adt {
            return None;
        }
        let path = match self.world.path_small(self.world.tys.a(ty)).as_str() {
            "std::net::tcp::Incoming" => "std::net::tcp::TcpStream",
            "std::os::unix::net::listener::Incoming" => "std::os::unix::net::stream::UnixStream",
            _ => return None,
        };
        self.world.path_def(path)
    }

    pub(super) fn iter_item_ty_extra(&mut self, ty: Ty) -> R<Option<Ty>> {
        if let Some(inner) = self.shunt_inner(ty)
            && let Some(item) = self.iter_item_ty(inner)?
        {
            return Ok(self.world.try_parts(item).map(|(value, _)| value));
        }
        if let Some(item) = self.empty_iter_item(ty) {
            return Ok(Some(item));
        }
        if let Some(c) = self.cycle_iter_offsets(ty)? {
            return self.iter_item_ty(c.iter_ty);
        }
        if self.world.tys.kind(ty) == K::Adt {
            let tp = self.world.path_small(self.world.tys.a(ty));
            if matches!(tp.as_str(), "core::char::ToUppercase" | "core::char::ToLowercase") {
                return Ok(Some(Tys::CHAR));
            }
            if matches!(
                tp.as_str(),
                "std::sync::mpsc::Iter" | "std::sync::mpsc::TryIter" | "std::sync::mpsc::IntoIter"
            ) && let Some(&elem) = self.world.tys.args_of(ty).last()
            {
                return Ok(Some(elem));
            }
            if tp == "std::path::Iter"
                && let Some(os_def) = self.world.path_def("std::ffi::os_str::OsStr")
            {
                let os_ty = self.world.tys.adt(os_def, &[]);
                return Ok(Some(self.world.tys.reference(os_ty, false)));
            }
            if tp == "core::iter::adapters::fuse::Fuse"
                && let Some(fuse) = self.fuse_iter_offsets(ty)?
            {
                return self.iter_item_ty(fuse.inner_ty);
            }
            if tp == "std::env::SplitPaths"
                && let Some(pb_def) = self.world.path_def("std::path::PathBuf")
            {
                return Ok(Some(self.world.tys.adt(pb_def, &[])));
            }
        }
        if let Some(d) = self.extract_offsets(ty)? {
            return Ok(Some(d.elem));
        }
        if let Some(d) = self.drain_iter_offsets(ty)? {
            return Ok(Some(d.elem_ty));
        }
        if let Some(sp) = self.splice_iter_offsets(ty)? {
            return Ok(Some(sp.drain.elem_ty));
        }
        if let Some(o) = self.once_iter_offsets(ty)? {
            return Ok(Some(o.elem_ty));
        }
        if let Some((_, elem_ty)) = self.repeat_element(ty)? {
            return Ok(Some(elem_ty));
        }
        if let Some((_, _, function)) = self.once_with_field(ty)? {
            return Ok(self.callable_ret_ty(function, 0));
        }
        if let Some((_, _, item_ty)) = self.repeat_with_iter_offsets(ty)? {
            return Ok(Some(item_ty));
        }
        if let Some(fl) = self.flatten_iter_offsets(ty)?
            && let Some(outer_item) = self.iter_item_ty(fl.outer_ty)?
            && self.flatten_into_iter_ok(outer_item, fl.inner_ty)?
        {
            return self.iter_item_ty(fl.inner_ty);
        }
        if let Some(r) = self.repeat_n_iter_offsets(ty)? {
            return Ok(Some(r.elem_ty));
        }
        if let Some(ck) = self.chunks_iter_offsets(ty)? {
            return Ok(Some(ck.item_ty));
        }
        if let Some(w) = self.windows_iter_offsets(ty)? {
            return Ok(Some(w.item_ty));
        }
        if self.world.tys.kind(ty) == K::RefMut {
            let inner = self.world.tys.inner(ty);
            if inner != ty {
                return self.iter_item_ty(inner);
            }
        }
        if self.chars_iter_offsets(ty)?.is_some() {
            return Ok(Some(Tys::CHAR));
        }
        if self.char_indices_iter_offsets(ty)?.is_some() {
            return Ok(Some(self.world.tys.tuple(&[Tys::USIZE, Tys::CHAR])));
        }
        if let Some(rl) = self.btree_range_layout(ty)? {
            let is_mut = self.world.name(self.world.tys.a(ty)) == "RangeMut";
            let key = self.world.tys.reference(rl.bt.k_ty, false);
            if rl.is_set {
                return Ok(Some(key));
            }
            let value = self.world.tys.reference(rl.bt.v_ty, is_mut);
            return Ok(Some(self.world.tys.tuple(&[key, value])));
        }
        if let Some(il) = self.btree_iter_layout(ty)? {
            return Ok(Some(self.btree_iter_item_ty(&il)));
        }
        if let Some(layout) = self.btree_union_layout(ty)? {
            return Ok(Some(self.btree_iter_item_ty(&layout.iter)));
        }
        if let Some(layout) = self.btree_search_layout(ty)? {
            return Ok(Some(self.btree_iter_item_ty(&layout.iter)));
        }
        if let Some(il) = self.hash_map_iter_layout(ty)? {
            return Ok(Some(self.hash_map_iter_item_ty(&il)));
        }
        if let Some(sb) = self.step_by_iter_offsets(ty)? {
            return self.iter_item_ty(sb.iter_ty);
        }
        if let Some(pk) = self.peekable_iter_offsets(ty)?
            && self.iter_item_ty(pk.iter_ty)?.is_some()
        {
            return Ok(Some(pk.item_ty));
        }
        if let Some(b) = self.str_bytes_iter_offsets(ty)? {
            return self.iter_item_ty(b.inner_ty);
        }
        if let Some(ed) = self.escape_default_offsets(ty)? {
            return Ok(Some(ed.item));
        }
        if self.str_split_char_iter_offsets(ty)?.is_some()
            || self.str_split_inclusive_char_iter_offsets(ty)?.is_some()
            || self.str_rsplit_char_iter_offsets(ty)?.is_some()
            || self.str_rsplitn_char_iter_offsets(ty)?.is_some()
            || self.str_splitn_char_iter_offsets(ty)?.is_some()
            || self.str_splitn_str_iter_offsets(ty)?.is_some()
            || self.str_split_pred_iter_offsets(ty)?.is_some()
            || self.str_split_str_iter_offsets(ty)?.is_some()
            || self.str_split_char_arr_iter_offsets(ty)?.is_some()
            || self.str_lines_iter_offsets(ty)?.is_some()
            || self.str_split_whitespace_iter_offsets(ty)?.is_some()
        {
            return Ok(Some(self.world.tys.reference(Tys::STR, false)));
        }
        if self.str_matches_iter_offsets(ty)?.is_some() || self.str_matches_char_iter_offsets(ty)?.is_some() {
            return Ok(Some(self.world.tys.reference(Tys::STR, false)));
        }
        if let Some((_, _, _, _, item_ty)) = self.vec_deque_iter_offsets(ty)? {
            return Ok(Some(item_ty));
        }
        if self.world.tys.kind(ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ty)) == "std::path::Ancestors"
            && let Some((_, opt_ty)) = self.field_offset_by_name(ty, "next")?
            && let Some(&item_ty) = self.world.tys.args_of(opt_ty).first()
        {
            return Ok(Some(item_ty));
        }
        if self.world.tys.kind(ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(ty)).as_str(),
                "alloc::io::util::Lines" | "alloc::io::util::Split"
            )
            && let Some((_, buf_ty)) = self.field_offset_by_name(ty, "buf")?
            && let Some(res_def) = self.world.prelude_def("Result", true)
            && let Some(err_def) = self
                .world
                .path_def("core::io::error::Error")
                .or_else(|| self.world.path_def("std::io::error::Error"))
        {
            let buf_ref = self.world.tys.reference(buf_ty, true);
            if self.can_emit_io_read_chunk(buf_ref)? {
                let err_ty = self.world.tys.adt(err_def, &[]);
                let is_lines = self.world.path_small(self.world.tys.a(ty)) == "alloc::io::util::Lines";
                if is_lines {
                    if let Some(str_def) = self.world.prelude_def("String", true) {
                        let str_ty = self.world.tys.adt(str_def, &[]);
                        return Ok(Some(self.world.tys.adt(res_def, &[str_ty, err_ty])));
                    }
                } else if let Some(vec_def) = self.world.prelude_def("Vec", true)
                    && let Some(glob_def) = self.world.path_def("alloc::alloc::Global")
                {
                    let glob_ty = self.world.tys.adt(glob_def, &[]);
                    let vec_ty = self.world.tys.adt(vec_def, &[Tys::U8, glob_ty]);
                    return Ok(Some(self.world.tys.adt(res_def, &[vec_ty, err_ty])));
                }
            }
        }
        if self.str_match_indices_iter_offsets(ty)?.is_some() || self.str_match_indices_char_iter_offsets(ty)?.is_some() {
            let sr = self.world.tys.reference(Tys::STR, false);
            return Ok(Some(self.world.tys.tuple(&[Tys::USIZE, sr])));
        }
        if let Some(c) = self.copied_iter_offsets(ty)? {
            return Ok(Some(c.elem_ty));
        }
        if let Some(c) = self.cloned_iter_offsets(ty)? {
            return Ok(Some(c.elem_ty));
        }
        if let Some(t) = self.take_iter_offsets(ty)? {
            return self.iter_item_ty(t.iter_ty);
        }
        if let Some(f) = self.filter_iter_offsets(ty)? {
            return self.iter_item_ty(f.iter_ty);
        }
        if let Some(m) = self.inspect_iter_offsets(ty)? {
            return self.iter_item_ty(m.iter_ty);
        }
        if let Some(mw) = self.option_map_offsets(ty)?
            && self.iter_item_ty(mw.iter_ty)?.is_some()
            && let Some(opt_out) = self.callable_ret_ty(mw.f_ty, 1 + usize::from(mw.state.is_some()))
            && self.world.tys.kind(opt_out) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(opt_out))
            && let Some(&inner) = self.world.tys.args_of(opt_out).first()
        {
            return Ok(Some(inner));
        }
        if let Some(chunk) = self.chunk_by_offsets(ty)? {
            return Ok(Some(chunk.slice_ty));
        }
        if let Some((_, v_ty, _, _, _, _)) = self.slice_split_iter_offsets(ty)? {
            return Ok(Some(v_ty));
        }
        if let Some((_, inner_ty, _, _, _)) = self.while_iter_offsets(ty)? {
            return self.iter_item_ty(inner_ty);
        }
        if let Some((_, _, _, dq_ty)) = self.vec_deque_drain_offsets(ty)?
            && let Some((_, _, _, _, elem_ty)) = self.vec_deque_field_offsets(dq_ty)?
        {
            return Ok(Some(elem_ty));
        }
        if self.str_split_ascii_ws_offsets(ty)?.is_some() {
            return Ok(Some(self.world.tys.reference(Tys::STR, false)));
        }
        if self.world.tys.kind(ty) == K::Adt && self.world.path_small(self.world.tys.a(ty)) == "core::str::iter::EncodeUtf16" {
            return Ok(Some(Ty(K::U16 as u32)));
        }
        if self.world.tys.kind(ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ty)) == "core::char::decode::DecodeUtf16"
            && let Some(res_def) = self.world.prelude_def("Result", true)
            && let Some(err_def) = self.world.path_def("core::char::decode::DecodeUtf16Error")
        {
            let err_ty = self.world.tys.adt(err_def, &[]);
            return Ok(Some(self.world.tys.adt(res_def, &[Tys::CHAR, err_ty])));
        }
        if self.is_read_bytes(ty)
            && let Some(result) = self.world.prelude_def("Result", true)
            && let Some(error) = self
                .world
                .path_def("core::io::error::Error")
                .or_else(|| self.world.path_def("std::io::error::Error"))
        {
            let err_ty = self.world.tys.adt(error, &[]);
            return Ok(Some(self.world.tys.adt(result, &[Tys::U8, err_ty])));
        }
        if let Some(ts_def) = self.incoming_stream(ty)
            && let Some(res_def) = self.world.prelude_def("Result", true)
            && let Some(err_def) = self
                .world
                .path_def("core::io::error::Error")
                .or_else(|| self.world.path_def("std::io::error::Error"))
        {
            let ts_ty = self.world.tys.adt(ts_def, &[]);
            let err_ty = self.world.tys.adt(err_def, &[]);
            return Ok(Some(self.world.tys.adt(res_def, &[ts_ty, err_ty])));
        }
        if let Some(fm) = self.filter_map_iter_offsets(ty)?
            && self.iter_item_ty(fm.iter_ty)?.is_some()
            && let Some(opt_out) = self.callable_unary_ret_ty(self.filter_map_callable(fm.f_ty))
            && self.world.tys.kind(opt_out) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(opt_out))
            && let Some(&inner) = self.world.tys.args_of(opt_out).first()
        {
            return Ok(Some(inner));
        }
        if let Some(m) = self.map_iter_offsets(ty)?
            && self.iter_item_ty(m.iter_ty)?.is_some()
            && let Some(out_ty) = self.callable_unary_ret_ty(m.f_ty)
        {
            return Ok(Some(out_ty));
        }
        if let Some((_, _, item_ty)) = self.concrete_iter_method(ty, "core::iter::traits::iterator::Iterator", "next") {
            return Ok(Some(item_ty));
        }
        Ok(None)
    }

    pub(super) fn emit_decode_utf8_char_back(&mut self, base: Value, end_pos: Value) -> (Value, Value) {
        let one64 = self.b.iconst(Type::I64, 1);
        let c_c0 = self.b.iconst(Type::I8, 0xc0);
        let c_80 = self.b.iconst(Type::I8, 0x80);
        let pos_var = self.b.declare_var(Type::I64);
        let start = self.b.binary(BinaryOp::Isub, end_pos, one64);
        self.b.def_var(pos_var, start);
        let hdr = self.b.create_block();
        let dec = self.b.create_block();
        let done = self.b.create_block();
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(hdr);
        let p = self.b.use_var(pos_var);
        let pp = self.b.cast(CastOp::Bitcast, Type::Ptr, p);
        let addr = self.b.binary(BinaryOp::Iadd, base, pp);
        let b = self.b.load(Type::I8, MemFlags::aligned(1), addr, 0);
        let m = self.b.binary(BinaryOp::Band, b, c_c0);
        let is_cont = self.b.icmp(IntCC::Eq, m, c_80);
        self.b.brif(is_cont, dec, &[], done, &[]);
        self.b.switch_to_block(dec);
        let prev = self.b.binary(BinaryOp::Isub, p, one64);
        self.b.def_var(pos_var, prev);
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(done);
        let lead = self.b.use_var(pos_var);
        let lp = self.b.cast(CastOp::Bitcast, Type::Ptr, lead);
        let laddr = self.b.binary(BinaryOp::Iadd, base, lp);
        let (ch, _) = self.emit_decode_utf8_char(laddr);
        (lead, ch)
    }

    pub(super) fn emit_decode_utf8_char(&mut self, p0: Value) -> (Value, Value) {
        let b0 = self.b.load(Type::I8, MemFlags::aligned(1), p0, 0);
        let b0_32 = self.b.cast(CastOp::Zext, Type::I32, b0);
        let c80 = self.b.iconst(Type::I32, 0x80);
        let is_ascii = self.b.icmp(IntCC::Ult, b0_32, c80);
        let ch_var = self.b.declare_var(Type::I32);
        let w_var = self.b.declare_var(Type::I64);
        let one64 = self.b.iconst(Type::I64, 1);
        self.b.def_var(ch_var, b0_32);
        self.b.def_var(w_var, one64);
        let non_ascii_bb = self.b.create_block();
        let b2_bb = self.b.create_block();
        let b34_bb = self.b.create_block();
        let b3_bb = self.b.create_block();
        let b4_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(is_ascii, done_bb, &[], non_ascii_bb, &[]);

        self.b.switch_to_block(non_ascii_bb);
        let ce0 = self.b.iconst(Type::I32, 0xe0);
        let is_2 = self.b.icmp(IntCC::Ult, b0_32, ce0);
        self.b.brif(is_2, b2_bb, &[], b34_bb, &[]);

        self.b.switch_to_block(b2_bb);
        let b1_2 = self.b.load(Type::I8, MemFlags::aligned(1), p0, 1);
        let b1_2_32 = self.b.cast(CastOp::Zext, Type::I32, b1_2);
        let m1f = self.b.iconst(Type::I32, 0x1f);
        let m3f = self.b.iconst(Type::I32, 0x3f);
        let s6 = self.b.iconst(Type::I32, 6);
        let t2 = self.b.binary(BinaryOp::Band, b0_32, m1f);
        let hi2 = self.b.binary(BinaryOp::Ishl, t2, s6);
        let lo2 = self.b.binary(BinaryOp::Band, b1_2_32, m3f);
        let ch2 = self.b.binary(BinaryOp::Bor, hi2, lo2);
        let two64 = self.b.iconst(Type::I64, 2);
        self.b.def_var(ch_var, ch2);
        self.b.def_var(w_var, two64);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(b34_bb);
        let cf0 = self.b.iconst(Type::I32, 0xf0);
        let is_3 = self.b.icmp(IntCC::Ult, b0_32, cf0);
        self.b.brif(is_3, b3_bb, &[], b4_bb, &[]);

        self.b.switch_to_block(b3_bb);
        let b1_3 = self.b.load(Type::I8, MemFlags::aligned(1), p0, 1);
        let b2_3 = self.b.load(Type::I8, MemFlags::aligned(1), p0, 2);
        let b1_3_32 = self.b.cast(CastOp::Zext, Type::I32, b1_3);
        let b2_3_32 = self.b.cast(CastOp::Zext, Type::I32, b2_3);
        let m0f = self.b.iconst(Type::I32, 0x0f);
        let m3f3 = self.b.iconst(Type::I32, 0x3f);
        let s12 = self.b.iconst(Type::I32, 12);
        let s6_3 = self.b.iconst(Type::I32, 6);
        let m0_3 = self.b.binary(BinaryOp::Band, b0_32, m0f);
        let p0_3 = self.b.binary(BinaryOp::Ishl, m0_3, s12);
        let m1_3 = self.b.binary(BinaryOp::Band, b1_3_32, m3f3);
        let p1_3 = self.b.binary(BinaryOp::Ishl, m1_3, s6_3);
        let p2_3 = self.b.binary(BinaryOp::Band, b2_3_32, m3f3);
        let t01_3 = self.b.binary(BinaryOp::Bor, p0_3, p1_3);
        let ch3 = self.b.binary(BinaryOp::Bor, t01_3, p2_3);
        let three64 = self.b.iconst(Type::I64, 3);
        self.b.def_var(ch_var, ch3);
        self.b.def_var(w_var, three64);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(b4_bb);
        let b1_4 = self.b.load(Type::I8, MemFlags::aligned(1), p0, 1);
        let b2_4 = self.b.load(Type::I8, MemFlags::aligned(1), p0, 2);
        let b3_4 = self.b.load(Type::I8, MemFlags::aligned(1), p0, 3);
        let b1_4_32 = self.b.cast(CastOp::Zext, Type::I32, b1_4);
        let b2_4_32 = self.b.cast(CastOp::Zext, Type::I32, b2_4);
        let b3_4_32 = self.b.cast(CastOp::Zext, Type::I32, b3_4);
        let m07 = self.b.iconst(Type::I32, 0x07);
        let m3f4 = self.b.iconst(Type::I32, 0x3f);
        let s18 = self.b.iconst(Type::I32, 18);
        let s12_4 = self.b.iconst(Type::I32, 12);
        let s6_4 = self.b.iconst(Type::I32, 6);
        let m0_4 = self.b.binary(BinaryOp::Band, b0_32, m07);
        let p0_4 = self.b.binary(BinaryOp::Ishl, m0_4, s18);
        let m1_4 = self.b.binary(BinaryOp::Band, b1_4_32, m3f4);
        let p1_4 = self.b.binary(BinaryOp::Ishl, m1_4, s12_4);
        let m2_4 = self.b.binary(BinaryOp::Band, b2_4_32, m3f4);
        let p2_4 = self.b.binary(BinaryOp::Ishl, m2_4, s6_4);
        let p3_4 = self.b.binary(BinaryOp::Band, b3_4_32, m3f4);
        let t01 = self.b.binary(BinaryOp::Bor, p0_4, p1_4);
        let t23 = self.b.binary(BinaryOp::Bor, p2_4, p3_4);
        let ch4 = self.b.binary(BinaryOp::Bor, t01, t23);
        let four64 = self.b.iconst(Type::I64, 4);
        self.b.def_var(ch_var, ch4);
        self.b.def_var(w_var, four64);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        (self.b.use_var(ch_var), self.b.use_var(w_var))
    }

    fn emit_decode_utf8_ws(&mut self, hs_ptr: Value, pos: Value) -> (Value, Value) {
        let pos_p = self.b.cast(CastOp::Bitcast, Type::Ptr, pos);
        let p0 = self.b.binary(BinaryOp::Iadd, hs_ptr, pos_p);
        let b0 = self.b.load(Type::I8, MemFlags::aligned(1), p0, 0);
        let b0_32 = self.b.cast(CastOp::Zext, Type::I32, b0);
        let c80 = self.b.iconst(Type::I32, 0x80);
        let is_ascii = self.b.icmp(IntCC::Ult, b0_32, c80);
        let clen_var = self.b.declare_var(Type::I64);
        let ws_var = self.b.declare_var(Type::I8);
        let one64 = self.b.iconst(Type::I64, 1);
        self.b.def_var(clen_var, one64);
        let zero8 = self.b.iconst(Type::I8, 0);
        self.b.def_var(ws_var, zero8);
        let ascii_bb = self.b.create_block();
        let non_ascii_bb = self.b.create_block();
        let b2_bb = self.b.create_block();
        let b34_bb = self.b.create_block();
        let b3_bb = self.b.create_block();
        let b4_bb = self.b.create_block();
        let check_uni_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        let ch_var = self.b.declare_var(Type::I32);
        self.b.def_var(ch_var, b0_32);
        self.b.brif(is_ascii, ascii_bb, &[], non_ascii_bb, &[]);

        self.b.switch_to_block(ascii_bb);
        let c20 = self.b.iconst(Type::I32, 0x20);
        let c09 = self.b.iconst(Type::I32, 0x09);
        let c0d = self.b.iconst(Type::I32, 0x0d);
        let is_sp = self.b.icmp(IntCC::Eq, b0_32, c20);
        let ge09 = self.b.icmp(IntCC::Uge, b0_32, c09);
        let le0d = self.b.icmp(IntCC::Ule, b0_32, c0d);
        let is_ctl = self.b.binary(BinaryOp::Band, ge09, le0d);
        let a_ws = self.b.binary(BinaryOp::Bor, is_sp, is_ctl);
        self.b.def_var(ws_var, a_ws);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(non_ascii_bb);
        let ce0 = self.b.iconst(Type::I32, 0xe0);
        let is_2 = self.b.icmp(IntCC::Ult, b0_32, ce0);
        self.b.brif(is_2, b2_bb, &[], b34_bb, &[]);

        self.b.switch_to_block(b2_bb);
        let b1_2 = self.b.load(Type::I8, MemFlags::aligned(1), p0, 1);
        let b1_2_32 = self.b.cast(CastOp::Zext, Type::I32, b1_2);
        let m1f = self.b.iconst(Type::I32, 0x1f);
        let m3f = self.b.iconst(Type::I32, 0x3f);
        let s6 = self.b.iconst(Type::I32, 6);
        let b0_m1f = self.b.binary(BinaryOp::Band, b0_32, m1f);
        let hi2 = self.b.binary(BinaryOp::Ishl, b0_m1f, s6);
        let lo2 = self.b.binary(BinaryOp::Band, b1_2_32, m3f);
        let cp2 = self.b.binary(BinaryOp::Bor, hi2, lo2);
        self.b.def_var(ch_var, cp2);
        let two64 = self.b.iconst(Type::I64, 2);
        self.b.def_var(clen_var, two64);
        self.b.jump(check_uni_bb, &[]);

        self.b.switch_to_block(b34_bb);
        let cf0 = self.b.iconst(Type::I32, 0xf0);
        let is_3 = self.b.icmp(IntCC::Ult, b0_32, cf0);
        self.b.brif(is_3, b3_bb, &[], b4_bb, &[]);

        self.b.switch_to_block(b3_bb);
        let b1_3_raw = self.b.load(Type::I8, MemFlags::aligned(1), p0, 1);
        let b1_3 = self.b.cast(CastOp::Zext, Type::I32, b1_3_raw);
        let b2_3_raw = self.b.load(Type::I8, MemFlags::aligned(1), p0, 2);
        let b2_3 = self.b.cast(CastOp::Zext, Type::I32, b2_3_raw);
        let m0f = self.b.iconst(Type::I32, 0x0f);
        let m3fb = self.b.iconst(Type::I32, 0x3f);
        let s12 = self.b.iconst(Type::I32, 12);
        let s6b = self.b.iconst(Type::I32, 6);
        let b0_m0f = self.b.binary(BinaryOp::Band, b0_32, m0f);
        let p3a = self.b.binary(BinaryOp::Ishl, b0_m0f, s12);
        let b1_m3f = self.b.binary(BinaryOp::Band, b1_3, m3fb);
        let p3b = self.b.binary(BinaryOp::Ishl, b1_m3f, s6b);
        let p3c = self.b.binary(BinaryOp::Band, b2_3, m3fb);
        let p3ab = self.b.binary(BinaryOp::Bor, p3a, p3b);
        let cp3 = self.b.binary(BinaryOp::Bor, p3ab, p3c);
        self.b.def_var(ch_var, cp3);
        let three64 = self.b.iconst(Type::I64, 3);
        self.b.def_var(clen_var, three64);
        self.b.jump(check_uni_bb, &[]);

        self.b.switch_to_block(b4_bb);
        let four64 = self.b.iconst(Type::I64, 4);
        self.b.def_var(clen_var, four64);
        self.b.def_var(ws_var, zero8);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(check_uni_bb);
        let ch = self.b.use_var(ch_var);
        let k85 = self.b.iconst(Type::I32, 0x0085);
        let ka0 = self.b.iconst(Type::I32, 0x00a0);
        let k1680 = self.b.iconst(Type::I32, 0x1680);
        let k2000 = self.b.iconst(Type::I32, 0x2000);
        let k200a = self.b.iconst(Type::I32, 0x200a);
        let k2028 = self.b.iconst(Type::I32, 0x2028);
        let k2029 = self.b.iconst(Type::I32, 0x2029);
        let k202f = self.b.iconst(Type::I32, 0x202f);
        let k205f = self.b.iconst(Type::I32, 0x205f);
        let k3000 = self.b.iconst(Type::I32, 0x3000);
        let w85 = self.b.icmp(IntCC::Eq, ch, k85);
        let wa0 = self.b.icmp(IntCC::Eq, ch, ka0);
        let w1680 = self.b.icmp(IntCC::Eq, ch, k1680);
        let ge2000 = self.b.icmp(IntCC::Uge, ch, k2000);
        let le200a = self.b.icmp(IntCC::Ule, ch, k200a);
        let w2000 = self.b.binary(BinaryOp::Band, ge2000, le200a);
        let w2028 = self.b.icmp(IntCC::Eq, ch, k2028);
        let w2029 = self.b.icmp(IntCC::Eq, ch, k2029);
        let w202f = self.b.icmp(IntCC::Eq, ch, k202f);
        let w205f = self.b.icmp(IntCC::Eq, ch, k205f);
        let w3000 = self.b.icmp(IntCC::Eq, ch, k3000);
        let u0 = self.b.binary(BinaryOp::Bor, w85, wa0);
        let u1 = self.b.binary(BinaryOp::Bor, w1680, w2000);
        let u2 = self.b.binary(BinaryOp::Bor, w2028, w2029);
        let u3 = self.b.binary(BinaryOp::Bor, w202f, w205f);
        let u01 = self.b.binary(BinaryOp::Bor, u0, u1);
        let u23 = self.b.binary(BinaryOp::Bor, u2, u3);
        let u0123 = self.b.binary(BinaryOp::Bor, u01, u23);
        let u_all = self.b.binary(BinaryOp::Bor, u0123, w3000);
        self.b.def_var(ws_var, u_all);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        (self.b.use_var(ws_var), self.b.use_var(clen_var))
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
        if let Some(d) = self.extract_offsets(iter_ty)? {
            return self.extract_next(iter_addr, d, ret_ty, (some_v, none_v), expr).map(Some);
        }
        if self.is_read_bytes(iter_ty) {
            return self.emit_read_byte(iter_addr, iter_ty, ret_ty, (some_v, none_v), expr);
        }
        if let Some(v) = self.emit_shunt_next(iter_addr, iter_ty, ret_ty, expr)? {
            return Ok(Some(v));
        }
        if let Some(v) = self.emit_env_vars_next(iter_addr, iter_ty, ret_ty, some_v, none_v)? {
            return Ok(Some(v));
        }
        if let Some(offsets) = self.range_inclusive_char_offsets(iter_ty)? {
            return self
                .emit_range_inclusive_char_next(iter_addr, &offsets, ret_ty, (some_v, none_v))
                .map(Some);
        }
        if let Some(fuse) = self.fuse_iter_offsets(iter_ty)?
            && self.iter_item_ty(fuse.inner_ty)?.is_some()
        {
            return self.emit_fuse_next(iter_addr, &fuse, ret_ty, (some_v, none_v), expr);
        }
        if self.world.tys.kind(iter_ty) == K::Adt && self.world.path_small(self.world.tys.a(iter_ty)) == "std::path::Iter" {
            let iter_ref = self.world.tys.reference(iter_ty, true);
            return self.try_lower_std_fs_path_env_method("next", &[(V::Scalar(iter_addr), iter_ref)], iter_ref, iter_ty, ret_ty, expr);
        }
        if self.empty_iter_item(iter_ty).is_some() {
            return self.construct(ret_ty, none_v, &[]).map(Some);
        }
        if let Some((offset, elem_ty)) = self.repeat_element(iter_ty)?
            && self.world.tys.args_of(ret_ty) == [elem_ty]
            && let Some(clone) = self.world.lang_def("clone").and_then(|t| self.world.trait_method(t, "clone"))
        {
            let addr = self.ptr_add(iter_addr, offset);
            let elem = self.lower_clone_value(addr, elem_ty, clone, expr)?;
            if self.dead() {
                return Ok(Some(V::Zst));
            }
            return self.construct(ret_ty, some_v, &[elem]).map(Some);
        }
        if let Some(repeat_with) = self.repeat_with_iter_offsets(iter_ty)?
            && self.world.tys.args_of(ret_ty) == [repeat_with.2]
        {
            return self.emit_repeat_with_next(iter_addr, repeat_with, ret_ty, some_v, expr).map(Some);
        }
        if let Some(v) = self.try_emit_flatten_next_via_trait(iter_addr, iter_ty, ret_ty, some_v, none_v, expr)? {
            return Ok(Some(v));
        }
        if let Some(c) = self.cycle_iter_offsets(iter_ty)?
            && self.iter_item_ty(c.iter_ty)?.is_some()
        {
            let current = self.ptr_add(iter_addr, c.iter_off);
            let original = self.ptr_add(iter_addr, c.orig_off);
            let step = self.b.create_block();
            let reset = self.b.create_block();
            let done = self.b.create_block();
            let retried = self.b.append_block_param(step, Type::I8);
            let zero = self.b.iconst(Type::I8, 0);
            self.b.jump(step, &[zero]);
            self.b.switch_to_block(step);
            let next = self
                .emit_iter_next(current, c.iter_ty, ret_ty, expr)?
                .ok_or(Error::Unsupported("Cycle source next", expr))?;
            let result = self.spill(next, ret_ty)?;
            let some = self
                .variant_test(result, ret_ty, some_v)?
                .ok_or(Error::Unsupported("Cycle item", expr))?;
            let stop = self.b.binary(BinaryOp::Bor, some, retried);
            self.b.brif(stop, done, &[], reset, &[]);
            self.b.switch_to_block(reset);
            let fresh = self.clone_cycle_source(original, c.iter_ty, expr)?;
            if !self.dead() {
                if self.needs_drop(c.iter_ty)? {
                    let pad = self.cleanup_pad()?;
                    self.drop_glue(current, c.iter_ty, pad)?;
                }
                self.store(Place::Mem(current, None), fresh, c.iter_ty)?;
                let one = self.b.iconst(Type::I8, 1);
                self.b.jump(step, &[one]);
            }
            self.b.switch_to_block(done);
            return self.read(result, ret_ty).map(Some);
        }
        if self.world.tys.kind(iter_ty) == K::Adt {
            let itp = self.world.path_small(self.world.tys.a(iter_ty));
            if matches!(itp.as_str(), "core::iter::sources::empty::Empty" | "core::iter::Empty") {
                return self.construct(ret_ty, none_v, &[]).map(Some);
            }
            if matches!(itp.as_str(), "core::char::ToUppercase" | "core::char::ToLowercase")
                && self.world.tys.args_of(ret_ty) == [Tys::CHAR]
            {
                let it_adt = self.world.tys.a(iter_ty);
                self.world.load_adt(it_adt);
                let (flay, ftys) = self.field_layout(iter_ty, NONE)?;
                if ftys.len() == 1 && self.world.tys.kind(ftys[0]) == K::Adt {
                    let cmi_ty = ftys[0];
                    let cmi_adt = self.world.tys.a(cmi_ty);
                    let cmi_addr = self.ptr_add(iter_addr, flay.offsets[0]);
                    self.world.load_adt(cmi_adt);
                    if let (Some(zero_v), Some(one_v), Some(two_v), Some(three_v)) = (
                        self.adt_variant_by_name(cmi_adt, "Zero"),
                        self.adt_variant_by_name(cmi_adt, "One"),
                        self.adt_variant_by_name(cmi_adt, "Two"),
                        self.adt_variant_by_name(cmi_adt, "Three"),
                    ) {
                        let cmi_place = Place::Mem(cmi_addr, None);
                        let dest = self.dest(ret_ty)?;
                        let b_zero = self.b.create_block();
                        let b_chk1 = self.b.create_block();
                        let b_one = self.b.create_block();
                        let b_chk2 = self.b.create_block();
                        let b_two = self.b.create_block();
                        let b_three = self.b.create_block();
                        let join = self.b.create_block();
                        if let Some(is_z) = self.variant_test(cmi_place, cmi_ty, zero_v)? {
                            self.b.brif(is_z, b_zero, &[], b_chk1, &[]);
                        } else {
                            self.b.jump(b_chk1, &[]);
                        }
                        self.b.switch_to_block(b_zero);
                        let nv = self.construct(ret_ty, none_v, &[])?;
                        if let Some(d) = dest {
                            self.store(d, nv, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(b_chk1);
                        if let Some(is_1) = self.variant_test(cmi_place, cmi_ty, one_v)? {
                            self.b.brif(is_1, b_one, &[], b_chk2, &[]);
                        } else {
                            self.b.jump(b_chk2, &[]);
                        }
                        self.b.switch_to_block(b_one);
                        let f10 = self.project_field_any(cmi_place, cmi_ty, one_v, 0, expr)?;
                        let c10 = self.read(f10, Tys::CHAR)?;
                        let z_state = self.construct(cmi_ty, zero_v, &[])?;
                        self.store(cmi_place, z_state, cmi_ty)?;
                        let sv1 = self.construct(ret_ty, some_v, &[c10])?;
                        if let Some(d) = dest {
                            self.store(d, sv1, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(b_chk2);
                        if let Some(is_2) = self.variant_test(cmi_place, cmi_ty, two_v)? {
                            self.b.brif(is_2, b_two, &[], b_three, &[]);
                        } else {
                            self.b.jump(b_three, &[]);
                        }
                        self.b.switch_to_block(b_two);
                        let f20 = self.project_field_any(cmi_place, cmi_ty, two_v, 0, expr)?;
                        let f21 = self.project_field_any(cmi_place, cmi_ty, two_v, 1, expr)?;
                        let c20 = self.read(f20, Tys::CHAR)?;
                        let c21 = self.read(f21, Tys::CHAR)?;
                        let s1 = self.construct(cmi_ty, one_v, &[c21])?;
                        self.store(cmi_place, s1, cmi_ty)?;
                        let sv2 = self.construct(ret_ty, some_v, &[c20])?;
                        if let Some(d) = dest {
                            self.store(d, sv2, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(b_three);
                        let f30 = self.project_field_any(cmi_place, cmi_ty, three_v, 0, expr)?;
                        let f31 = self.project_field_any(cmi_place, cmi_ty, three_v, 1, expr)?;
                        let f32 = self.project_field_any(cmi_place, cmi_ty, three_v, 2, expr)?;
                        let c30 = self.read(f30, Tys::CHAR)?;
                        let c31 = self.read(f31, Tys::CHAR)?;
                        let c32 = self.read(f32, Tys::CHAR)?;
                        let s2 = self.construct(cmi_ty, two_v, &[c31, c32])?;
                        self.store(cmi_place, s2, cmi_ty)?;
                        let sv3 = self.construct(ret_ty, some_v, &[c30])?;
                        if let Some(d) = dest {
                            self.store(d, sv3, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(join);
                        return match dest {
                            Some(d) => self.read(d, ret_ty).map(Some),
                            None => Ok(Some(V::Zst)),
                        };
                    }
                    let (cmi_flay, cmi_ftys) = self.field_layout(cmi_ty, NONE)?;
                    if cmi_ftys.len() == 1 && self.array_into_iter_offsets(cmi_ftys[0])?.is_some() {
                        let arr_addr = self.ptr_add(cmi_addr, cmi_flay.offsets[0]);
                        return self.emit_iter_next(arr_addr, cmi_ftys[0], ret_ty, expr);
                    }
                }
            }
            if matches!(
                itp.as_str(),
                "std::sync::mpsc::Iter" | "std::sync::mpsc::TryIter" | "std::sync::mpsc::IntoIter"
            ) && let Some(&elem_ty) = self.world.tys.args_of(iter_ty).last()
                && self.world.tys.args_of(ret_ty) == [elem_ty]
            {
                let chan = if itp != "std::sync::mpsc::IntoIter" {
                    let rx_ref = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, 0);
                    self.b.load(Type::Ptr, MemFlags::aligned(8), rx_ref, 0)
                } else {
                    self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, 0)
                };
                return self.emit_mpsc_recv_opt(chan, elem_ty, ret_ty, some_v, none_v, itp == "std::sync::mpsc::TryIter");
            }
        }
        if self.world.tys.kind(iter_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(iter_ty)) == "std::env::SplitPaths"
            && self.world.tys.args_of(ret_ty).len() == 1
        {
            let pb_ty = self.world.tys.arg(ret_ty, 0);
            if self.vec_field_offsets(pb_ty)?.is_some() {
                let dest = self.dest(ret_ty)?;
                let cur_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, 0);
                let rem_len = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, 8);
                let zero64 = self.b.iconst(Type::I64, 0);
                let one64 = self.b.iconst(Type::I64, 1);
                let neg1 = self.b.iconst(Type::I64, (-1i64) as u64 as u128);
                let done_flag = self.b.icmp(IntCC::Slt, rem_len, zero64);
                let none_bb = self.b.create_block();
                let scan_init = self.b.create_block();
                let scan_hdr = self.b.create_block();
                let scan_body = self.b.create_block();
                let found_bb = self.b.create_block();
                let last_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(done_flag, none_bb, &[], scan_init, &[]);

                self.b.switch_to_block(none_bb);
                let nv = self.construct(ret_ty, none_v, &[])?;
                if let Some(d) = dest {
                    self.store(d, nv, ret_ty)?;
                }
                self.b.jump(join, &[]);

                self.b.switch_to_block(scan_init);
                let idx_var = self.b.declare_var(Type::I64);
                self.b.def_var(idx_var, zero64);
                self.b.jump(scan_hdr, &[]);

                self.b.switch_to_block(scan_hdr);
                let idx = self.b.use_var(idx_var);
                let more = self.b.icmp(IntCC::Ult, idx, rem_len);
                self.b.brif(more, scan_body, &[], last_bb, &[]);

                self.b.switch_to_block(scan_body);
                let idx_p = self.b.cast(CastOp::Bitcast, Type::Ptr, idx);
                let at = self.b.binary(BinaryOp::Iadd, cur_ptr, idx_p);
                let ch = self.b.load(Type::I8, MemFlags::aligned(1), at, 0);
                let colon = self.b.iconst(Type::I8, b':' as u128);
                let is_col = self.b.icmp(IntCC::Eq, ch, colon);
                let nidx = self.b.binary(BinaryOp::Iadd, idx, one64);
                self.b.def_var(idx_var, nidx);
                self.b.brif(is_col, found_bb, &[], scan_hdr, &[]);

                self.b.switch_to_block(found_bb);
                let Some(pb1) = self.alloc_vec_from_slice(cur_ptr, idx, pb_ty, expr)? else {
                    return Ok(None);
                };
                let step = self.b.binary(BinaryOp::Iadd, idx, one64);
                let step_p = self.b.cast(CastOp::Bitcast, Type::Ptr, step);
                let next_ptr = self.b.binary(BinaryOp::Iadd, cur_ptr, step_p);
                let next_rem = self.b.binary(BinaryOp::Isub, rem_len, step);
                self.b.store(MemFlags::aligned(8), next_ptr, iter_addr, 0);
                self.b.store(MemFlags::aligned(8), next_rem, iter_addr, 8);
                let sv1 = self.construct(ret_ty, some_v, &[pb1])?;
                if let Some(d) = dest {
                    self.store(d, sv1, ret_ty)?;
                }
                self.b.jump(join, &[]);

                self.b.switch_to_block(last_bb);
                let Some(pb2) = self.alloc_vec_from_slice(cur_ptr, rem_len, pb_ty, expr)? else {
                    return Ok(None);
                };
                self.b.store(MemFlags::aligned(8), neg1, iter_addr, 8);
                let sv2 = self.construct(ret_ty, some_v, &[pb2])?;
                if let Some(d) = dest {
                    self.store(d, sv2, ret_ty)?;
                }
                self.b.jump(join, &[]);

                self.b.switch_to_block(join);
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }
        if let Some((off, option, function)) = self.once_with_field(iter_ty)?
            && let Some(item) = self.callable_ret_ty(function, 0)
            && self.world.tys.args_of(ret_ty) == [item]
        {
            let state = Place::Mem(self.ptr_add(iter_addr, off), None);
            let present = self
                .variant_test(state, option, some_v)?
                .ok_or(Error::Unsupported("OnceWith state", expr))?;
            let dest = self.dest(ret_ty)?;
            let call = self.b.create_block();
            let empty = self.b.create_block();
            let done = self.b.create_block();
            self.b.brif(present, call, &[], empty, &[]);
            self.b.switch_to_block(call);
            let field = self.project_field_any(state, option, some_v, 0, expr)?;
            let value = self.read(field, function)?;
            let lay = self.lay(function)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            self.store(Place::Mem(slot, None), value, function)?;
            let none = self.construct(option, none_v, &[])?;
            self.store(state, none, option)?;
            let output = self.call_iter_fn(slot, function, &[], item, expr)?;
            if !self.dead() {
                let value = self.construct(ret_ty, some_v, &[output])?;
                if let Some(dst) = dest {
                    self.store(dst, value, ret_ty)?;
                }
                self.b.jump(done, &[]);
            }
            self.b.switch_to_block(empty);
            let value = self.construct(ret_ty, none_v, &[])?;
            if let Some(dst) = dest {
                self.store(dst, value, ret_ty)?;
            }
            self.b.jump(done, &[]);
            self.b.switch_to_block(done);
            return match dest {
                Some(dst) => self.read(dst, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }
        if let Some(o) = self.once_iter_offsets(iter_ty)? {
            let inner_addr = self.ptr_add(iter_addr, o.inner_off);
            return self.emit_iter_next(inner_addr, o.inner_ty, ret_ty, expr);
        }
        if let Some(il) = self.btree_iter_layout(iter_ty)? {
            return self.emit_btree_iter_step(iter_addr, &il, false, ret_ty, expr);
        }
        if let Some(layout) = self.btree_union_layout(iter_ty)? {
            return self.emit_btree_union_next(iter_addr, &layout, ret_ty, expr);
        }
        if let Some(layout) = self.btree_search_layout(iter_ty)? {
            return self.emit_btree_search_next(iter_addr, &layout, ret_ty, expr);
        }
        if let Some(rl) = self.btree_range_layout(iter_ty)? {
            return self.emit_btree_range_step(iter_addr, &rl, false, ret_ty, expr);
        }
        if self.world.tys.kind(iter_ty) == K::RefMut {
            let inner = self.world.tys.inner(iter_ty);
            if inner != iter_ty {
                let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, 0);
                return self.emit_iter_next(inner_ptr, inner, ret_ty, expr);
            }
        }
        if let Some(b) = self.str_bytes_iter_offsets(iter_ty)? {
            let inner_addr = self.ptr_add(iter_addr, b.inner_off);
            return self.emit_iter_next(inner_addr, b.inner_ty, ret_ty, expr);
        }
        if let Some((fo_off, it_off, _it_ty, ch)) = self.char_indices_iter_offsets(iter_ty)? {
            let fo = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, fo_off as i32);
            let ptr = self
                .b
                .load(Type::Ptr, MemFlags::aligned(8), iter_addr, (it_off + ch.ptr_off) as i32);
            let end = self
                .b
                .load(Type::Ptr, MemFlags::aligned(8), iter_addr, (it_off + ch.end_off) as i32);
            let empty = self.b.icmp(IntCC::Eq, ptr, end);
            let dest = self.dest(ret_ty)?;
            let some_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(empty, none_bb, &[], some_bb, &[]);
            self.b.switch_to_block(some_bb);
            let b0 = self.b.load(Type::I8, MemFlags::aligned(1), ptr, 0);
            let b0_32 = self.b.cast(CastOp::Zext, Type::I32, b0);
            let c80 = self.b.iconst(Type::I32, 0x80);
            let ce0 = self.b.iconst(Type::I32, 0xe0);
            let cf0 = self.b.iconst(Type::I32, 0xf0);
            let m3f = self.b.iconst(Type::I32, 0x3f);
            let s6 = self.b.iconst(Type::I32, 6);
            let s12 = self.b.iconst(Type::I32, 12);
            let is_1 = self.b.icmp(IntCC::Ult, b0_32, c80);
            let is_2 = self.b.icmp(IntCC::Ult, b0_32, ce0);
            let is_3 = self.b.icmp(IntCC::Ult, b0_32, cf0);
            let ch_var = self.b.declare_var(Type::I32);
            let adv_var = self.b.declare_var(Type::I64);
            let b1_bb = self.b.create_block();
            let c2_bb = self.b.create_block();
            let b2_bb = self.b.create_block();
            let c3_bb = self.b.create_block();
            let b3_bb = self.b.create_block();
            let b4_bb = self.b.create_block();
            let dec_done = self.b.create_block();
            self.b.brif(is_1, b1_bb, &[], c2_bb, &[]);
            self.b.switch_to_block(b1_bb);
            self.b.def_var(ch_var, b0_32);
            let adv1 = self.b.iconst(Type::I64, 1);
            self.b.def_var(adv_var, adv1);
            self.b.jump(dec_done, &[]);
            self.b.switch_to_block(c2_bb);
            self.b.brif(is_2, b2_bb, &[], c3_bb, &[]);
            self.b.switch_to_block(b2_bb);
            let m1f = self.b.iconst(Type::I32, 0x1f);
            let b1_raw = self.b.load(Type::I8, MemFlags::aligned(1), ptr, 1);
            let b1 = self.b.cast(CastOp::Zext, Type::I32, b1_raw);
            let p0 = self.b.binary(BinaryOp::Band, b0_32, m1f);
            let p0s = self.b.binary(BinaryOp::Ishl, p0, s6);
            let p1 = self.b.binary(BinaryOp::Band, b1, m3f);
            let v2 = self.b.binary(BinaryOp::Bor, p0s, p1);
            self.b.def_var(ch_var, v2);
            let adv2 = self.b.iconst(Type::I64, 2);
            self.b.def_var(adv_var, adv2);
            self.b.jump(dec_done, &[]);
            self.b.switch_to_block(c3_bb);
            self.b.brif(is_3, b3_bb, &[], b4_bb, &[]);
            self.b.switch_to_block(b3_bb);
            let m0f = self.b.iconst(Type::I32, 0x0f);
            let b1_3r = self.b.load(Type::I8, MemFlags::aligned(1), ptr, 1);
            let b1_3 = self.b.cast(CastOp::Zext, Type::I32, b1_3r);
            let b2_3r = self.b.load(Type::I8, MemFlags::aligned(1), ptr, 2);
            let b2_3 = self.b.cast(CastOp::Zext, Type::I32, b2_3r);
            let q0 = self.b.binary(BinaryOp::Band, b0_32, m0f);
            let q0s = self.b.binary(BinaryOp::Ishl, q0, s12);
            let q1 = self.b.binary(BinaryOp::Band, b1_3, m3f);
            let q1s = self.b.binary(BinaryOp::Ishl, q1, s6);
            let q2 = self.b.binary(BinaryOp::Band, b2_3, m3f);
            let q01 = self.b.binary(BinaryOp::Bor, q0s, q1s);
            let v3 = self.b.binary(BinaryOp::Bor, q01, q2);
            self.b.def_var(ch_var, v3);
            let adv3 = self.b.iconst(Type::I64, 3);
            self.b.def_var(adv_var, adv3);
            self.b.jump(dec_done, &[]);
            self.b.switch_to_block(b4_bb);
            let m07 = self.b.iconst(Type::I32, 0x07);
            let s18 = self.b.iconst(Type::I32, 18);
            let b1_4r = self.b.load(Type::I8, MemFlags::aligned(1), ptr, 1);
            let b1_4 = self.b.cast(CastOp::Zext, Type::I32, b1_4r);
            let b2_4r = self.b.load(Type::I8, MemFlags::aligned(1), ptr, 2);
            let b2_4 = self.b.cast(CastOp::Zext, Type::I32, b2_4r);
            let b3_4r = self.b.load(Type::I8, MemFlags::aligned(1), ptr, 3);
            let b3_4 = self.b.cast(CastOp::Zext, Type::I32, b3_4r);
            let r0 = self.b.binary(BinaryOp::Band, b0_32, m07);
            let r0s = self.b.binary(BinaryOp::Ishl, r0, s18);
            let r1 = self.b.binary(BinaryOp::Band, b1_4, m3f);
            let r1s = self.b.binary(BinaryOp::Ishl, r1, s12);
            let r2 = self.b.binary(BinaryOp::Band, b2_4, m3f);
            let r2s = self.b.binary(BinaryOp::Ishl, r2, s6);
            let r3 = self.b.binary(BinaryOp::Band, b3_4, m3f);
            let r01 = self.b.binary(BinaryOp::Bor, r0s, r1s);
            let r012 = self.b.binary(BinaryOp::Bor, r01, r2s);
            let v4 = self.b.binary(BinaryOp::Bor, r012, r3);
            self.b.def_var(ch_var, v4);
            let adv4 = self.b.iconst(Type::I64, 4);
            self.b.def_var(adv_var, adv4);
            self.b.jump(dec_done, &[]);
            self.b.switch_to_block(dec_done);
            let adv = self.b.use_var(adv_var);
            let adv_p = self.b.cast(CastOp::Bitcast, Type::Ptr, adv);
            let next_ptr = self.b.binary(BinaryOp::Iadd, ptr, adv_p);
            let next_fo = self.b.binary(BinaryOp::Iadd, fo, adv);
            self.b
                .store(MemFlags::aligned(8), next_ptr, iter_addr, (it_off + ch.ptr_off) as i32);
            self.b.store(MemFlags::aligned(8), next_fo, iter_addr, fo_off as i32);
            let tup_ty = self.world.tys.arg(ret_ty, 0);
            let tup_lay = self.lay(tup_ty)?;
            let tslot = self.slot(tup_lay.size, tup_lay.align)?;
            let t0 = self.ptr_add(tslot, tup_lay.offsets[0]);
            self.store(Place::Mem(t0, None), V::Scalar(fo), Tys::USIZE)?;
            let t1 = self.ptr_add(tslot, tup_lay.offsets[1]);
            let ch_out = self.b.use_var(ch_var);
            self.store(Place::Mem(t1, None), V::Scalar(ch_out), Tys::CHAR)?;
            let tv = self.read(Place::Mem(tslot, None), tup_ty)?;
            let sv = self.construct(ret_ty, some_v, &[tv])?;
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
        if let Some(ch) = self.chars_iter_offsets(iter_ty)? {
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, ch.ptr_off as i32);
            let end = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, ch.end_off as i32);
            let has = self.b.icmp(IntCC::Ne, ptr, end);
            let dest = self.dest(ret_ty)?;
            let some_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(has, some_bb, &[], none_bb, &[]);

            self.b.switch_to_block(some_bb);
            let (code, width) = self.emit_decode_utf8_char(ptr);
            let w_p = self.b.cast(CastOp::Bitcast, Type::Ptr, width);
            let next_ptr = self.b.binary(BinaryOp::Iadd, ptr, w_p);
            self.b.store(MemFlags::aligned(8), next_ptr, iter_addr, ch.ptr_off as i32);
            let sval = self.construct(ret_ty, some_v, &[V::Scalar(code)])?;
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
        if let Some(c) = self.copied_iter_offsets(iter_ty)? {
            let ref_ty = self.world.tys.reference(c.elem_ty, false);
            let inner_opt_ty = self.world.tys.adt(opt_def, &[ref_ty]);
            let inner_addr = self.ptr_add(iter_addr, c.it_off);
            if let Some(inner_opt) = self.emit_iter_next(inner_addr, c.it_ty, inner_opt_ty, expr)? {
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
                    let elem_v = self.read(Place::Mem(elem_ptr, None), c.elem_ty)?;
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
        if let Some(t) = self.take_iter_offsets(iter_ty)? {
            let n = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, t.n_off as i32);
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let has_left = self.b.icmp(IntCC::Ne, n, zero64);
            let dest = self.dest(ret_ty)?;
            let step_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(has_left, step_bb, &[], none_bb, &[]);
            self.b.switch_to_block(step_bb);
            let new_n = self.b.binary(BinaryOp::Isub, n, one64);
            self.b.store(MemFlags::aligned(8), new_n, iter_addr, t.n_off as i32);
            let inner_addr = self.ptr_add(iter_addr, t.iter_off);
            let Some(iv) = self.emit_iter_next(inner_addr, t.iter_ty, ret_ty, expr)? else {
                return Ok(None);
            };
            if !self.dead() {
                if let Some(dst) = dest {
                    self.store(dst, iv, ret_ty)?;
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
        if let Some(chunk) = self.chunk_by_offsets(iter_ty)? {
            return self.emit_chunk_by(iter_addr, chunk, ret_ty, (some_v, none_v), false, expr);
        }
        if let Some(mw) = self.option_map_offsets(iter_ty)?
            && let Some(item_ty) = self.iter_item_ty(mw.iter_ty)?
            && let Some(opt_out) = self.callable_ret_ty(mw.f_ty, 1 + usize::from(mw.state.is_some()))
            && opt_out == ret_ty
        {
            let inner_addr = self.ptr_add(iter_addr, mw.iter_off);
            let f_addr = self.ptr_add(iter_addr, mw.f_off);
            let inner_opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
            let dest = self.dest(ret_ty)?;
            let call_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            let Some(inner_opt) = self.emit_iter_next(inner_addr, mw.iter_ty, inner_opt_ty, expr)? else {
                return Ok(None);
            };
            if !self.dead() {
                let inner_place = self.spill(inner_opt, inner_opt_ty)?;
                let Some(is_some) = self.variant_test(inner_place, inner_opt_ty, some_v)? else {
                    return Ok(None);
                };
                self.b.brif(is_some, call_bb, &[], none_bb, &[]);
                self.b.switch_to_block(call_bb);
                let item_p = self.project_field_any(inner_place, inner_opt_ty, some_v, 0, expr)?;
                let item_v = self.read(item_p, item_ty)?;
                let arg = (item_v, item_ty);
                let mapped = if let Some((off, ty)) = mw.state {
                    let state = (V::Scalar(self.ptr_add(iter_addr, off)), self.world.tys.reference(ty, true));
                    self.call_iter_fn(f_addr, mw.f_ty, &[state, arg], ret_ty, expr)?
                } else {
                    self.call_iter_fn(f_addr, mw.f_ty, &[arg], ret_ty, expr)?
                };
                if !self.dead() {
                    if let Some(dst) = dest {
                        self.store(dst, mapped, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                }
                self.b.switch_to_block(none_bb);
                let nv = self.construct(ret_ty, none_v, &[])?;
                if let Some(dst) = dest {
                    self.store(dst, nv, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(join);
                return match dest {
                    Some(dst) => self.read(dst, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }
        if self.slice_split_iter_offsets(iter_ty)?.is_some() {
            return self.emit_slice_split_step(iter_addr, iter_ty, ret_ty, (some_v, none_v), false, expr);
        }
        if let Some(fm) = self.filter_map_iter_offsets(iter_ty)?
            && let Some(item_ty) = self.iter_item_ty(fm.iter_ty)?
            && let Some(opt_out) = self.callable_unary_ret_ty(self.filter_map_callable(fm.f_ty))
            && opt_out == ret_ty
        {
            let inner_addr = self.ptr_add(iter_addr, fm.iter_off);
            let f_addr = self.ptr_add(iter_addr, fm.f_off);
            let inner_opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
            let dest = self.dest(ret_ty)?;
            let loop_bb = self.b.create_block();
            let call_bb = self.b.create_block();
            let accept_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.jump(loop_bb, &[]);
            self.b.switch_to_block(loop_bb);
            let Some(inner_opt) = self.emit_iter_next(inner_addr, fm.iter_ty, inner_opt_ty, expr)? else {
                return Ok(None);
            };
            if !self.dead() {
                let inner_place = self.spill(inner_opt, inner_opt_ty)?;
                let Some(is_some) = self.variant_test(inner_place, inner_opt_ty, some_v)? else {
                    return Ok(None);
                };
                self.b.brif(is_some, call_bb, &[], none_bb, &[]);
                self.b.switch_to_block(call_bb);
                let item_p = self.project_field_any(inner_place, inner_opt_ty, some_v, 0, expr)?;
                let item_v = self.read(item_p, item_ty)?;
                let arg = (item_v, item_ty);
                let mapped = self.call_iter_fn(f_addr, fm.f_ty, &[arg], ret_ty, expr)?;
                if !self.dead() {
                    let mp = self.spill(mapped, ret_ty)?;
                    let Some(m_some) = self.variant_test(mp, ret_ty, some_v)? else {
                        return Ok(None);
                    };
                    self.b.brif(m_some, accept_bb, &[], loop_bb, &[]);
                    self.b.switch_to_block(accept_bb);
                    if let Some(dst) = dest {
                        let mv = self.read(mp, ret_ty)?;
                        self.store(dst, mv, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                }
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
        if let Some(f) = self.filter_iter_offsets(iter_ty)?
            && let Some(item_ty) = self.iter_item_ty(f.iter_ty)?
            && self.world.tys.args_of(ret_ty) == [item_ty]
        {
            let inner_addr = self.ptr_add(iter_addr, f.iter_off);
            let pred_addr = self.ptr_add(iter_addr, f.pred_off);
            let item_ref_ty = self.world.tys.reference(item_ty, false);
            let dest = self.dest(ret_ty)?;
            let loop_bb = self.b.create_block();
            let check_bb = self.b.create_block();
            let accept_bb = self.b.create_block();
            let reject_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.jump(loop_bb, &[]);
            self.b.switch_to_block(loop_bb);
            let Some(inner_opt) = self.emit_iter_next(inner_addr, f.iter_ty, ret_ty, expr)? else {
                return Ok(None);
            };
            if !self.dead() {
                let inner_place = self.spill(inner_opt, ret_ty)?;
                let Some(is_some) = self.variant_test(inner_place, ret_ty, some_v)? else {
                    return Ok(None);
                };
                self.b.brif(is_some, check_bb, &[], none_bb, &[]);
                self.b.switch_to_block(check_bb);
                let item_p = self.project_field_any(inner_place, ret_ty, some_v, 0, expr)?;
                let item_addr = self.place_addr(item_p, item_ty, expr)?;
                let pred_arg = (V::Scalar(item_addr), item_ref_ty);
                let pred_res = self.call_iter_fn(pred_addr, f.pred_ty, &[pred_arg], Tys::BOOL, expr)?;
                if !self.dead() {
                    let keep = self.scalar(pred_res, Tys::BOOL)?;
                    self.b.brif(keep, accept_bb, &[], reject_bb, &[]);
                    self.b.switch_to_block(accept_bb);
                    let item_v = self.read(item_p, item_ty)?;
                    let sval = self.construct(ret_ty, some_v, &[item_v])?;
                    if let Some(dst) = dest {
                        self.store(dst, sval, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(reject_bb);
                    if self.needs_drop(item_ty)? {
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(item_addr, item_ty, pad)?;
                    }
                    if !self.dead() {
                        self.b.jump(loop_bb, &[]);
                    }
                }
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
        if let Some(sp) = self.str_lines_iter_offsets(iter_ty)? {
            let dest = self.dest(ret_ty)?;
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            let one64 = self.b.iconst(Type::I64, 1);
            let nl8 = self.b.iconst(Type::I8, b'\n' as u128);
            let cr8 = self.b.iconst(Type::I8, b'\r' as u128);

            let finished = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, sp.finished_off as i32);
            let is_fin = self.b.icmp(IntCC::Ne, finished, zero8);
            let search_init = self.b.create_block();
            let scan_hdr = self.b.create_block();
            let scan_body = self.b.create_block();
            let scan_step = self.b.create_block();
            let match_bb = self.b.create_block();
            let check_cr_bb = self.b.create_block();
            let emit_match_bb = self.b.create_block();
            let end_bb = self.b.create_block();
            let emit_end_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();

            self.b.brif(is_fin, none_bb, &[], search_init, &[]);

            self.b.switch_to_block(search_init);
            let hs_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, sp.haystack_off as i32);
            let start = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.start_off as i32);
            let end = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.end_off as i32);
            let finger0 = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.finger_off as i32);
            let fback = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.finger_back_off as i32);
            let f_var = self.b.declare_var(Type::I64);
            self.b.def_var(f_var, finger0);
            self.b.jump(scan_hdr, &[]);

            self.b.switch_to_block(scan_hdr);
            let cur_f = self.b.use_var(f_var);
            let in_bounds = self.b.icmp(IntCC::Ult, cur_f, fback);
            self.b.brif(in_bounds, scan_body, &[], end_bb, &[]);

            self.b.switch_to_block(scan_body);
            let cur_f_p = self.b.cast(CastOp::Bitcast, Type::Ptr, cur_f);
            let h_addr = self.b.binary(BinaryOp::Iadd, hs_ptr, cur_f_p);
            let h_byte = self.b.load(Type::I8, MemFlags::aligned(1), h_addr, 0);
            let is_nl = self.b.icmp(IntCC::Eq, h_byte, nl8);
            self.b.brif(is_nl, match_bb, &[], scan_step, &[]);

            self.b.switch_to_block(scan_step);
            let next_f = self.b.binary(BinaryOp::Iadd, cur_f, one64);
            self.b.def_var(f_var, next_f);
            self.b.jump(scan_hdr, &[]);

            self.b.switch_to_block(match_bb);
            let match_a = self.b.use_var(f_var);
            let next_start = self.b.binary(BinaryOp::Iadd, match_a, one64);
            self.b.store(MemFlags::aligned(8), next_start, iter_addr, sp.finger_off as i32);
            self.b.store(MemFlags::aligned(8), next_start, iter_addr, sp.start_off as i32);
            let at_end = self.b.icmp(IntCC::Uge, next_start, end);
            let fin_val = self.b.select(at_end, one8, zero8);
            self.b.store(MemFlags::aligned(1), fin_val, iter_addr, sp.finished_off as i32);
            let line_end_var = self.b.declare_var(Type::I64);
            self.b.def_var(line_end_var, match_a);
            let has_prev = self.b.icmp(IntCC::Ugt, match_a, start);
            self.b.brif(has_prev, check_cr_bb, &[], emit_match_bb, &[]);

            self.b.switch_to_block(check_cr_bb);
            let prev_idx = self.b.binary(BinaryOp::Isub, match_a, one64);
            let prev_p = self.b.cast(CastOp::Bitcast, Type::Ptr, prev_idx);
            let prev_addr = self.b.binary(BinaryOp::Iadd, hs_ptr, prev_p);
            let prev_b = self.b.load(Type::I8, MemFlags::aligned(1), prev_addr, 0);
            let is_cr = self.b.icmp(IntCC::Eq, prev_b, cr8);
            let adj_end = self.b.select(is_cr, prev_idx, match_a);
            self.b.def_var(line_end_var, adj_end);
            self.b.jump(emit_match_bb, &[]);

            self.b.switch_to_block(emit_match_bb);
            let line_end = self.b.use_var(line_end_var);
            let start_p = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
            let slice_ptr = self.b.binary(BinaryOp::Iadd, hs_ptr, start_p);
            let slice_len = self.b.binary(BinaryOp::Isub, line_end, start);
            let sval = self.construct(ret_ty, some_v, &[V::Pair(slice_ptr, slice_len)])?;
            if let Some(d) = dest {
                self.store(d, sval, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(end_bb);
            self.b.store(MemFlags::aligned(1), one8, iter_addr, sp.finished_off as i32);
            self.b.store(MemFlags::aligned(8), end, iter_addr, sp.finger_off as i32);
            self.b.store(MemFlags::aligned(8), end, iter_addr, sp.start_off as i32);
            let has_tail = self.b.icmp(IntCC::Ult, start, end);
            self.b.brif(has_tail, emit_end_bb, &[], none_bb, &[]);

            self.b.switch_to_block(emit_end_bb);
            let end_start_p = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
            let tail_ptr = self.b.binary(BinaryOp::Iadd, hs_ptr, end_start_p);
            let tail_len = self.b.binary(BinaryOp::Isub, end, start);
            let tval = self.construct(ret_ty, some_v, &[V::Pair(tail_ptr, tail_len)])?;
            if let Some(d) = dest {
                self.store(d, tval, ret_ty)?;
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
        if let Some(sp) = self.str_split_char_iter_offsets(iter_ty)? {
            let str_ref_ty = self.world.tys.reference(Tys::STR, false);
            let dest = self.dest(ret_ty)?;
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);

            let finished = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, sp.finished_off as i32);
            let is_fin = self.b.icmp(IntCC::Ne, finished, zero8);
            let search_init = self.b.create_block();
            let scan_hdr = self.b.create_block();
            let scan_body = self.b.create_block();
            let cmp_hdr = self.b.create_block();
            let cmp_body = self.b.create_block();
            let cmp_step = self.b.create_block();
            let scan_step = self.b.create_block();
            let match_bb = self.b.create_block();
            let end_bb = self.b.create_block();
            let emit_end_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();

            self.b.brif(is_fin, none_bb, &[], search_init, &[]);

            self.b.switch_to_block(search_init);
            let hs_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, sp.haystack_off as i32);
            let start = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.start_off as i32);
            let end = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.end_off as i32);
            let finger0 = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.finger_off as i32);
            let fback = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.finger_back_off as i32);
            let u8_sz_b = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, sp.utf8_size_off as i32);
            let u8_sz = self.b.cast(CastOp::Zext, Type::I64, u8_sz_b);
            let enc_ptr = self.ptr_add(iter_addr, sp.utf8_encoded_off);
            let f_var = self.b.declare_var(Type::I64);
            self.b.def_var(f_var, finger0);
            self.b.jump(scan_hdr, &[]);

            self.b.switch_to_block(scan_hdr);
            let cur_f = self.b.use_var(f_var);
            let end_of_pat = self.b.binary(BinaryOp::Iadd, cur_f, u8_sz);
            let in_bounds = self.b.icmp(IntCC::Ule, end_of_pat, fback);
            self.b.brif(in_bounds, scan_body, &[], end_bb, &[]);

            self.b.switch_to_block(scan_body);
            let k_var = self.b.declare_var(Type::I64);
            self.b.def_var(k_var, zero64);
            self.b.jump(cmp_hdr, &[]);

            self.b.switch_to_block(cmp_hdr);
            let k = self.b.use_var(k_var);
            let k_more = self.b.icmp(IntCC::Ult, k, u8_sz);
            self.b.brif(k_more, cmp_body, &[], match_bb, &[]);

            self.b.switch_to_block(cmp_body);
            let fk = self.b.binary(BinaryOp::Iadd, cur_f, k);
            let fk_p = self.b.cast(CastOp::Bitcast, Type::Ptr, fk);
            let h_addr = self.b.binary(BinaryOp::Iadd, hs_ptr, fk_p);
            let h_byte = self.b.load(Type::I8, MemFlags::aligned(1), h_addr, 0);
            let k_p = self.b.cast(CastOp::Bitcast, Type::Ptr, k);
            let n_addr = self.b.binary(BinaryOp::Iadd, enc_ptr, k_p);
            let n_byte = self.b.load(Type::I8, MemFlags::aligned(1), n_addr, 0);
            let same = self.b.icmp(IntCC::Eq, h_byte, n_byte);
            self.b.brif(same, cmp_step, &[], scan_step, &[]);

            self.b.switch_to_block(cmp_step);
            let next_k = self.b.binary(BinaryOp::Iadd, k, one64);
            self.b.def_var(k_var, next_k);
            self.b.jump(cmp_hdr, &[]);

            self.b.switch_to_block(scan_step);
            let next_f = self.b.binary(BinaryOp::Iadd, cur_f, one64);
            self.b.def_var(f_var, next_f);
            self.b.jump(scan_hdr, &[]);

            self.b.switch_to_block(match_bb);
            let match_a = self.b.use_var(f_var);
            let match_b = self.b.binary(BinaryOp::Iadd, match_a, u8_sz);
            self.b.store(MemFlags::aligned(8), match_b, iter_addr, sp.finger_off as i32);
            self.b.store(MemFlags::aligned(8), match_b, iter_addr, sp.start_off as i32);
            let start_p = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
            let slice_ptr = self.b.binary(BinaryOp::Iadd, hs_ptr, start_p);
            let slice_len = self.b.binary(BinaryOp::Isub, match_a, start);
            let sval = self.construct(ret_ty, some_v, &[V::Pair(slice_ptr, slice_len)])?;
            if let Some(dst) = dest {
                self.store(dst, sval, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(end_bb);
            self.b.store(MemFlags::aligned(8), fback, iter_addr, sp.finger_off as i32);
            self.b.store(MemFlags::aligned(1), one8, iter_addr, sp.finished_off as i32);
            let allow_tr = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, sp.allow_trailing_off as i32);
            let allow_b = self.b.icmp(IntCC::Ne, allow_tr, zero8);
            let rem_len = self.b.binary(BinaryOp::Isub, end, start);
            let has_rem = self.b.icmp(IntCC::Ugt, rem_len, zero64);
            let do_emit = self.b.binary(BinaryOp::Bor, allow_b, has_rem);
            self.b.brif(do_emit, emit_end_bb, &[], none_bb, &[]);

            self.b.switch_to_block(emit_end_bb);
            let estart_p = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
            let eslice_ptr = self.b.binary(BinaryOp::Iadd, hs_ptr, estart_p);
            let esval = self.construct(ret_ty, some_v, &[V::Pair(eslice_ptr, rem_len)])?;
            let _ = str_ref_ty;
            if let Some(dst) = dest {
                self.store(dst, esval, ret_ty)?;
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
        if let Some(sp) = self.splice_iter_offsets(iter_ty)? {
            let drain_addr = self.ptr_add(iter_addr, sp.drain_off);
            return self.emit_iter_next_extra(drain_addr, sp.drain_ty, ret_ty, some_v, none_v, expr);
        }
        if let Some(w) = self.windows_iter_offsets(iter_ty)? {
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, w.v_off as i32);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, (w.v_off + 8) as i32);
            let sz = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, w.size_off as i32);
            let has = self.b.icmp(IntCC::Uge, len, sz);
            let elem_lay = self.lay(w.elem_ty)?;
            let dest = self.dest(ret_ty)?;
            let some_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(has, some_bb, &[], none_bb, &[]);

            self.b.switch_to_block(some_bb);
            let one = self.b.iconst(Type::I64, 1);
            let rem_len = self.b.binary(BinaryOp::Isub, len, one);
            let rem_ptr = if elem_lay.size == 0 {
                ptr
            } else {
                let step = self.b.iconst(Type::Ptr, elem_lay.size as u128);
                self.b.binary(BinaryOp::Iadd, ptr, step)
            };
            self.b.store(MemFlags::aligned(8), rem_ptr, iter_addr, w.v_off as i32);
            self.b.store(MemFlags::aligned(8), rem_len, iter_addr, (w.v_off + 8) as i32);
            let sval = self.construct(ret_ty, some_v, &[V::Pair(ptr, sz)])?;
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
        if let Some(c) = self.cloned_iter_offsets(iter_ty)? {
            let ref_ty = self.world.tys.reference(c.elem_ty, false);
            let inner_opt_ty = self.world.tys.adt(opt_def, &[ref_ty]);
            let inner_addr = self.ptr_add(iter_addr, c.it_off);
            let clone_trait = self
                .world
                .path_def("core::clone::Clone")
                .or_else(|| self.world.prelude_def("Clone", true));
            let clone_def = clone_trait.and_then(|t| self.world.trait_method(t, "clone"));
            if let Some(clone_def) = clone_def
                && let Some(inner_opt) = self.emit_iter_next(inner_addr, c.it_ty, inner_opt_ty, expr)?
            {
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
                    let cloned = self.lower_clone_value(elem_ptr, c.elem_ty, clone_def, expr)?;
                    if !self.dead() {
                        let sv = self.construct(ret_ty, some_v, &[cloned])?;
                        if let Some(d) = dest {
                            self.store(d, sv, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                    }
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
        if let Some(ed) = self.escape_default_offsets(iter_ty)? {
            let dest = self.dest(ret_ty)?;
            let start = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, ed.start_off as i32);
            let end = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, ed.end_off as i32);
            let has_more = self.b.icmp(IntCC::Ult, start, end);
            let some_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(has_more, some_bb, &[], none_bb, &[]);
            self.b.switch_to_block(some_bb);
            let s64 = self.b.cast(CastOp::Zext, Type::I64, start);
            let sp = self.b.cast(CastOp::Bitcast, Type::Ptr, s64);
            let data_base = self.ptr_add(iter_addr, ed.data_off);
            let b_addr = self.b.binary(BinaryOp::Iadd, data_base, sp);
            let byte_val = self.b.load(Type::I8, MemFlags::aligned(1), b_addr, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            let next_s = self.b.binary(BinaryOp::Iadd, start, one8);
            self.b.store(MemFlags::aligned(1), next_s, iter_addr, ed.start_off as i32);
            let item = if ed.item == Tys::CHAR {
                self.b.cast(CastOp::Zext, Type::I32, byte_val)
            } else {
                byte_val
            };
            let sv = self.construct(ret_ty, some_v, &[V::Scalar(item)])?;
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
        if let Some(sp) = self.str_split_inclusive_char_iter_offsets(iter_ty)? {
            let dest = self.dest(ret_ty)?;
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let finished = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, sp.finished_off as i32);
            let is_fin = self.b.icmp(IntCC::Ne, finished, zero8);
            let search_init = self.b.create_block();
            let scan_hdr = self.b.create_block();
            let scan_body = self.b.create_block();
            let cmp_hdr = self.b.create_block();
            let cmp_body = self.b.create_block();
            let cmp_step = self.b.create_block();
            let scan_step = self.b.create_block();
            let match_bb = self.b.create_block();
            let end_bb = self.b.create_block();
            let emit_end_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(is_fin, none_bb, &[], search_init, &[]);

            self.b.switch_to_block(search_init);
            let hs_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, sp.haystack_off as i32);
            let start = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.start_off as i32);
            let end = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.end_off as i32);
            let u8_sz_b = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, sp.utf8_size_off as i32);
            let u8_sz = self.b.cast(CastOp::Zext, Type::I64, u8_sz_b);
            let enc_ptr = self.ptr_add(iter_addr, sp.utf8_encoded_off);
            let f_var = self.b.declare_var(Type::I64);
            self.b.def_var(f_var, start);
            self.b.jump(scan_hdr, &[]);

            self.b.switch_to_block(scan_hdr);
            let cur_f = self.b.use_var(f_var);
            let end_of_pat = self.b.binary(BinaryOp::Iadd, cur_f, u8_sz);
            let in_bounds = self.b.icmp(IntCC::Ule, end_of_pat, end);
            self.b.brif(in_bounds, scan_body, &[], end_bb, &[]);

            self.b.switch_to_block(scan_body);
            let k_var = self.b.declare_var(Type::I64);
            self.b.def_var(k_var, zero64);
            self.b.jump(cmp_hdr, &[]);

            self.b.switch_to_block(cmp_hdr);
            let k = self.b.use_var(k_var);
            let k_more = self.b.icmp(IntCC::Ult, k, u8_sz);
            self.b.brif(k_more, cmp_body, &[], match_bb, &[]);

            self.b.switch_to_block(cmp_body);
            let fk = self.b.binary(BinaryOp::Iadd, cur_f, k);
            let fk_p = self.b.cast(CastOp::Bitcast, Type::Ptr, fk);
            let h_addr = self.b.binary(BinaryOp::Iadd, hs_ptr, fk_p);
            let h_byte = self.b.load(Type::I8, MemFlags::aligned(1), h_addr, 0);
            let kp = self.b.cast(CastOp::Bitcast, Type::Ptr, k);
            let e_addr = self.b.binary(BinaryOp::Iadd, enc_ptr, kp);
            let e_byte = self.b.load(Type::I8, MemFlags::aligned(1), e_addr, 0);
            let eq = self.b.icmp(IntCC::Eq, h_byte, e_byte);
            self.b.brif(eq, cmp_step, &[], scan_step, &[]);

            self.b.switch_to_block(cmp_step);
            let nk = self.b.binary(BinaryOp::Iadd, k, one64);
            self.b.def_var(k_var, nk);
            self.b.jump(cmp_hdr, &[]);

            self.b.switch_to_block(scan_step);
            let nf = self.b.binary(BinaryOp::Iadd, cur_f, one64);
            self.b.def_var(f_var, nf);
            self.b.jump(scan_hdr, &[]);

            self.b.switch_to_block(match_bb);
            let seg_end = self.b.binary(BinaryOp::Iadd, cur_f, u8_sz);
            self.b.store(MemFlags::aligned(8), seg_end, iter_addr, sp.start_off as i32);
            self.b.store(MemFlags::aligned(8), seg_end, iter_addr, sp.finger_off as i32);
            let at_end = self.b.icmp(IntCC::Uge, seg_end, end);
            let fin_v = self.b.select(at_end, one8, zero8);
            self.b.store(MemFlags::aligned(1), fin_v, iter_addr, sp.finished_off as i32);
            let sp_p = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
            let slice_ptr = self.b.binary(BinaryOp::Iadd, hs_ptr, sp_p);
            let slice_len = self.b.binary(BinaryOp::Isub, seg_end, start);
            let sval = self.construct(ret_ty, some_v, &[V::Pair(slice_ptr, slice_len)])?;
            if let Some(d) = dest {
                self.store(d, sval, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(end_bb);
            self.b.store(MemFlags::aligned(1), one8, iter_addr, sp.finished_off as i32);
            self.b.store(MemFlags::aligned(8), end, iter_addr, sp.start_off as i32);
            let has_tail = self.b.icmp(IntCC::Ult, start, end);
            self.b.brif(has_tail, emit_end_bb, &[], none_bb, &[]);

            self.b.switch_to_block(emit_end_bb);
            let sp_p = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
            let tail_ptr = self.b.binary(BinaryOp::Iadd, hs_ptr, sp_p);
            let tail_len = self.b.binary(BinaryOp::Isub, end, start);
            let tval = self.construct(ret_ty, some_v, &[V::Pair(tail_ptr, tail_len)])?;
            if let Some(d) = dest {
                self.store(d, tval, ret_ty)?;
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
        if let Some(sp) = self.str_rsplit_char_iter_offsets(iter_ty)? {
            return self.emit_str_split_char_back(iter_addr, sp, ret_ty, some_v, none_v);
        }
        if let Some(sn) = self.str_rsplitn_char_iter_offsets(iter_ty)? {
            let sp = sn.sp;
            let dest = self.dest(ret_ty)?;
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let cnt = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sn.count_off as i32);
            let finished = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, sp.finished_off as i32);
            let cnt_zero = self.b.icmp(IntCC::Eq, cnt, zero64);
            let is_fin = self.b.icmp(IntCC::Ne, finished, zero8);
            let stop = self.b.binary(BinaryOp::Bor, cnt_zero, is_fin);
            let active_bb = self.b.create_block();
            let search_init = self.b.create_block();
            let scan_hdr = self.b.create_block();
            let cmp_hdr = self.b.create_block();
            let cmp_body = self.b.create_block();
            let cmp_step = self.b.create_block();
            let scan_step = self.b.create_block();
            let dec_bb = self.b.create_block();
            let match_bb = self.b.create_block();
            let end_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(stop, none_bb, &[], active_bb, &[]);

            self.b.switch_to_block(active_bb);
            let ncnt = self.b.binary(BinaryOp::Isub, cnt, one64);
            self.b.store(MemFlags::aligned(8), ncnt, iter_addr, sn.count_off as i32);
            let hs_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, sp.haystack_off as i32);
            let start = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.start_off as i32);
            let end = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.end_off as i32);
            let is_last = self.b.icmp(IntCC::Eq, ncnt, zero64);
            self.b.brif(is_last, end_bb, &[], search_init, &[]);

            self.b.switch_to_block(search_init);
            let u8_sz_b = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, sp.utf8_size_off as i32);
            let u8_sz = self.b.cast(CastOp::Zext, Type::I64, u8_sz_b);
            let enc_ptr = self.ptr_add(iter_addr, sp.utf8_encoded_off);
            let rem = self.b.binary(BinaryOp::Isub, end, start);
            let fits = self.b.icmp(IntCC::Uge, rem, u8_sz);
            let f_var = self.b.declare_var(Type::I64);
            let init_f = self.b.binary(BinaryOp::Isub, end, u8_sz);
            self.b.def_var(f_var, init_f);
            self.b.brif(fits, scan_hdr, &[], end_bb, &[]);

            self.b.switch_to_block(scan_hdr);
            let cur_f = self.b.use_var(f_var);
            let k_var = self.b.declare_var(Type::I64);
            self.b.def_var(k_var, zero64);
            self.b.jump(cmp_hdr, &[]);

            self.b.switch_to_block(cmp_hdr);
            let k = self.b.use_var(k_var);
            let k_more = self.b.icmp(IntCC::Ult, k, u8_sz);
            self.b.brif(k_more, cmp_body, &[], match_bb, &[]);

            self.b.switch_to_block(cmp_body);
            let fk = self.b.binary(BinaryOp::Iadd, cur_f, k);
            let fk_p = self.b.cast(CastOp::Bitcast, Type::Ptr, fk);
            let h_addr = self.b.binary(BinaryOp::Iadd, hs_ptr, fk_p);
            let h_byte = self.b.load(Type::I8, MemFlags::aligned(1), h_addr, 0);
            let kp = self.b.cast(CastOp::Bitcast, Type::Ptr, k);
            let e_addr = self.b.binary(BinaryOp::Iadd, enc_ptr, kp);
            let e_byte = self.b.load(Type::I8, MemFlags::aligned(1), e_addr, 0);
            let eq = self.b.icmp(IntCC::Eq, h_byte, e_byte);
            self.b.brif(eq, cmp_step, &[], scan_step, &[]);

            self.b.switch_to_block(cmp_step);
            let nk = self.b.binary(BinaryOp::Iadd, k, one64);
            self.b.def_var(k_var, nk);
            self.b.jump(cmp_hdr, &[]);

            self.b.switch_to_block(scan_step);
            let at_start = self.b.icmp(IntCC::Ule, cur_f, start);
            self.b.brif(at_start, end_bb, &[], dec_bb, &[]);

            self.b.switch_to_block(dec_bb);
            let pf = self.b.binary(BinaryOp::Isub, cur_f, one64);
            self.b.def_var(f_var, pf);
            self.b.jump(scan_hdr, &[]);

            self.b.switch_to_block(match_bb);
            self.b.store(MemFlags::aligned(8), cur_f, iter_addr, sp.end_off as i32);
            self.b.store(MemFlags::aligned(8), cur_f, iter_addr, sp.finger_back_off as i32);
            let seg_start = self.b.binary(BinaryOp::Iadd, cur_f, u8_sz);
            let sp_p = self.b.cast(CastOp::Bitcast, Type::Ptr, seg_start);
            let slice_ptr = self.b.binary(BinaryOp::Iadd, hs_ptr, sp_p);
            let slice_len = self.b.binary(BinaryOp::Isub, end, seg_start);
            let sval = self.construct(ret_ty, some_v, &[V::Pair(slice_ptr, slice_len)])?;
            if let Some(d) = dest {
                self.store(d, sval, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(end_bb);
            self.b.store(MemFlags::aligned(1), one8, iter_addr, sp.finished_off as i32);
            let sp_p = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
            let tail_ptr = self.b.binary(BinaryOp::Iadd, hs_ptr, sp_p);
            let tail_len = self.b.binary(BinaryOp::Isub, end, start);
            let tval = self.construct(ret_ty, some_v, &[V::Pair(tail_ptr, tail_len)])?;
            if let Some(d) = dest {
                self.store(d, tval, ret_ty)?;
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
        if let Some(il) = self.hash_map_iter_layout(iter_ty)? {
            return self.emit_hashmap_raw_iter_next(iter_addr, &il, ret_ty, expr);
        }
        if let Some(sb) = self.step_by_iter_offsets(iter_ty)?
            && let Some(item_ty) = self.iter_item_ty(sb.iter_ty)?
        {
            let opt_def = self.world.tys.a(ret_ty);
            let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
                return Ok(None);
            };
            let dest = self.dest(ret_ty)?;
            let zero8 = self.b.iconst(Type::I8, 0);
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let ft = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, sb.first_take_off as i32);
            let is_ft = self.b.icmp(IntCC::Ne, ft, zero8);
            let inner_addr = self.ptr_add(iter_addr, sb.iter_off);
            let ft_bb = self.b.create_block();
            let skip_init = self.b.create_block();
            let skip_hdr = self.b.create_block();
            let skip_body = self.b.create_block();
            let skip_drop = self.b.create_block();
            let take_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(is_ft, ft_bb, &[], skip_init, &[]);

            self.b.switch_to_block(ft_bb);
            self.b.store(MemFlags::aligned(1), zero8, iter_addr, sb.first_take_off as i32);
            self.b.jump(take_bb, &[]);

            self.b.switch_to_block(skip_init);
            let rem_var = self.b.declare_var(Type::I64);
            let smo = self
                .b
                .load(Type::I64, MemFlags::aligned(8), iter_addr, sb.step_minus_one_off as i32);
            self.b.def_var(rem_var, smo);
            self.b.jump(skip_hdr, &[]);

            self.b.switch_to_block(skip_hdr);
            let rem = self.b.use_var(rem_var);
            let more = self.b.icmp(IntCC::Ne, rem, zero64);
            self.b.brif(more, skip_body, &[], take_bb, &[]);

            self.b.switch_to_block(skip_body);
            let Some(sk_val) = self.emit_iter_next(inner_addr, sb.iter_ty, ret_ty, expr)? else {
                return Ok(None);
            };
            if !self.dead() {
                let sp = self.spill(sk_val, ret_ty)?;
                if let Some(d) = dest {
                    let sv = self.read(sp, ret_ty)?;
                    self.store(d, sv, ret_ty)?;
                }
                let is_some = self.variant_test(sp, ret_ty, some_v)?;
                if let Some(c) = is_some {
                    self.b.brif(c, skip_drop, &[], join, &[]);
                } else {
                    self.b.jump(skip_drop, &[]);
                }
                self.b.switch_to_block(skip_drop);
                if self.needs_drop(item_ty)? {
                    let fp = self.project_field_any(sp, ret_ty, some_v, 0, expr)?;
                    let fa = self.place_addr(fp, item_ty, expr)?;
                    let pad = self.cleanup_pad()?;
                    self.drop_glue(fa, item_ty, pad)?;
                }
                if !self.dead() {
                    let nrem = self.b.binary(BinaryOp::Isub, rem, one64);
                    self.b.def_var(rem_var, nrem);
                    self.b.jump(skip_hdr, &[]);
                }
            }

            self.b.switch_to_block(take_bb);
            let Some(tk_val) = self.emit_iter_next(inner_addr, sb.iter_ty, ret_ty, expr)? else {
                return Ok(None);
            };
            if !self.dead() {
                if let Some(d) = dest {
                    self.store(d, tk_val, ret_ty)?;
                }
                self.b.jump(join, &[]);
            }

            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }
        if let Some(sn) = self.str_splitn_char_iter_offsets(iter_ty)? {
            let sp = sn.sp;
            let dest = self.dest(ret_ty)?;
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let cnt = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sn.count_off as i32);
            let finished = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, sp.finished_off as i32);
            let cnt_zero = self.b.icmp(IntCC::Eq, cnt, zero64);
            let is_fin = self.b.icmp(IntCC::Ne, finished, zero8);
            let stop = self.b.binary(BinaryOp::Bor, cnt_zero, is_fin);
            let active_bb = self.b.create_block();
            let search_init = self.b.create_block();
            let scan_hdr = self.b.create_block();
            let cmp_hdr = self.b.create_block();
            let cmp_body = self.b.create_block();
            let cmp_step = self.b.create_block();
            let scan_step = self.b.create_block();
            let match_bb = self.b.create_block();
            let end_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(stop, none_bb, &[], active_bb, &[]);

            self.b.switch_to_block(active_bb);
            let ncnt = self.b.binary(BinaryOp::Isub, cnt, one64);
            self.b.store(MemFlags::aligned(8), ncnt, iter_addr, sn.count_off as i32);
            let hs_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, sp.haystack_off as i32);
            let start = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.start_off as i32);
            let end = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.end_off as i32);
            let is_last = self.b.icmp(IntCC::Eq, ncnt, zero64);
            self.b.brif(is_last, end_bb, &[], search_init, &[]);

            self.b.switch_to_block(search_init);
            let u8_sz_b = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, sp.utf8_size_off as i32);
            let u8_sz = self.b.cast(CastOp::Zext, Type::I64, u8_sz_b);
            let enc_ptr = self.ptr_add(iter_addr, sp.utf8_encoded_off);
            let rem = self.b.binary(BinaryOp::Isub, end, start);
            let fits = self.b.icmp(IntCC::Uge, rem, u8_sz);
            let f_var = self.b.declare_var(Type::I64);
            let limit = self.b.binary(BinaryOp::Isub, end, u8_sz);
            self.b.def_var(f_var, start);
            self.b.brif(fits, scan_hdr, &[], end_bb, &[]);

            self.b.switch_to_block(scan_hdr);
            let cur_f = self.b.use_var(f_var);
            let in_bounds = self.b.icmp(IntCC::Ule, cur_f, limit);
            let k_init = self.b.create_block();
            self.b.brif(in_bounds, k_init, &[], end_bb, &[]);

            self.b.switch_to_block(k_init);
            let k_var = self.b.declare_var(Type::I64);
            self.b.def_var(k_var, zero64);
            self.b.jump(cmp_hdr, &[]);

            self.b.switch_to_block(cmp_hdr);
            let k = self.b.use_var(k_var);
            let k_more = self.b.icmp(IntCC::Ult, k, u8_sz);
            self.b.brif(k_more, cmp_body, &[], match_bb, &[]);

            self.b.switch_to_block(cmp_body);
            let fk = self.b.binary(BinaryOp::Iadd, cur_f, k);
            let fk_p = self.b.cast(CastOp::Bitcast, Type::Ptr, fk);
            let h_addr = self.b.binary(BinaryOp::Iadd, hs_ptr, fk_p);
            let h_byte = self.b.load(Type::I8, MemFlags::aligned(1), h_addr, 0);
            let kp = self.b.cast(CastOp::Bitcast, Type::Ptr, k);
            let e_addr = self.b.binary(BinaryOp::Iadd, enc_ptr, kp);
            let e_byte = self.b.load(Type::I8, MemFlags::aligned(1), e_addr, 0);
            let eq = self.b.icmp(IntCC::Eq, h_byte, e_byte);
            self.b.brif(eq, cmp_step, &[], scan_step, &[]);

            self.b.switch_to_block(cmp_step);
            let nk = self.b.binary(BinaryOp::Iadd, k, one64);
            self.b.def_var(k_var, nk);
            self.b.jump(cmp_hdr, &[]);

            self.b.switch_to_block(scan_step);
            let nf = self.b.binary(BinaryOp::Iadd, cur_f, one64);
            self.b.def_var(f_var, nf);
            self.b.jump(scan_hdr, &[]);

            self.b.switch_to_block(match_bb);
            let new_start = self.b.binary(BinaryOp::Iadd, cur_f, u8_sz);
            self.b.store(MemFlags::aligned(8), new_start, iter_addr, sp.start_off as i32);
            let start_p = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
            let seg_ptr = self.b.binary(BinaryOp::Iadd, hs_ptr, start_p);
            let seg_len = self.b.binary(BinaryOp::Isub, cur_f, start);
            let sv = self.construct(ret_ty, some_v, &[V::Pair(seg_ptr, seg_len)])?;
            if let Some(d) = dest {
                self.store(d, sv, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(end_bb);
            self.b.store(MemFlags::aligned(1), one8, iter_addr, sp.finished_off as i32);
            let start_p2 = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
            let tail_ptr = self.b.binary(BinaryOp::Iadd, hs_ptr, start_p2);
            let tail_len = self.b.binary(BinaryOp::Isub, end, start);
            let sv2 = self.construct(ret_ty, some_v, &[V::Pair(tail_ptr, tail_len)])?;
            if let Some(d) = dest {
                self.store(d, sv2, ret_ty)?;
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
        if let Some(sp) = self.str_split_pred_iter_offsets(iter_ty)? {
            let dest = self.dest(ret_ty)?;
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            let finished = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, sp.finished_off as i32);
            let is_fin = self.b.icmp(IntCC::Ne, finished, zero8);
            let search_init = self.b.create_block();
            let scan_hdr = self.b.create_block();
            let scan_body = self.b.create_block();
            let match_bb = self.b.create_block();
            let scan_step = self.b.create_block();
            let end_bb = self.b.create_block();
            let emit_end_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(is_fin, none_bb, &[], search_init, &[]);

            self.b.switch_to_block(search_init);
            let hs_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, sp.haystack_off as i32);
            let start = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.start_off as i32);
            let end = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.end_off as i32);
            let f_var = self.b.declare_var(Type::I64);
            let w_var = self.b.declare_var(Type::I64);
            self.b.def_var(f_var, start);
            if let Some(off) = sp.count_off {
                let count = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, off as i32);
                let zero = self.b.iconst(Type::I64, 0);
                let one = self.b.iconst(Type::I64, 1);
                let exhausted = self.b.icmp(IntCC::Eq, count, zero);
                let active = self.b.create_block();
                self.b.brif(exhausted, none_bb, &[], active, &[]);
                self.b.switch_to_block(active);
                let rest = self.b.binary(BinaryOp::Isub, count, one);
                self.b.store(MemFlags::aligned(8), rest, iter_addr, off as i32);
                let last = self.b.icmp(IntCC::Eq, rest, zero);
                self.b.brif(last, end_bb, &[], scan_hdr, &[]);
            } else {
                self.b.jump(scan_hdr, &[]);
            }

            self.b.switch_to_block(scan_hdr);
            let cur_f = self.b.use_var(f_var);
            let more = self.b.icmp(IntCC::Ult, cur_f, end);
            self.b.brif(more, scan_body, &[], end_bb, &[]);

            self.b.switch_to_block(scan_body);
            let fp = self.b.cast(CastOp::Bitcast, Type::Ptr, cur_f);
            let cp = self.b.binary(BinaryOp::Iadd, hs_ptr, fp);
            let (ch, w) = self.emit_decode_utf8_char(cp);
            self.b.def_var(w_var, w);
            let pred_addr = self.ptr_add(iter_addr, sp.pred_off);
            let matched_v = if self.world.tys.kind(sp.pred_ty) == K::Closure {
                self.call_closure_place_with_pad(Place::Mem(pred_addr, None), sp.pred_ty, &[(V::Scalar(ch), Tys::CHAR)], None, expr)?
            } else {
                let pv = self.read(Place::Mem(pred_addr, None), sp.pred_ty)?;
                self.call_callable_val(pv, sp.pred_ty, &[(V::Scalar(ch), Tys::CHAR)], Tys::BOOL, expr)?
            };
            if !self.dead() {
                let m = self.scalar(matched_v, Tys::BOOL)?;
                self.b.brif(m, match_bb, &[], scan_step, &[]);
            }

            self.b.switch_to_block(scan_step);
            let cw = self.b.use_var(w_var);
            let nf = self.b.binary(BinaryOp::Iadd, cur_f, cw);
            self.b.def_var(f_var, nf);
            self.b.jump(scan_hdr, &[]);

            self.b.switch_to_block(match_bb);
            let mw = self.b.use_var(w_var);
            let next_start = self.b.binary(BinaryOp::Iadd, cur_f, mw);
            self.b.store(MemFlags::aligned(8), next_start, iter_addr, sp.start_off as i32);
            if sp.inclusive {
                let at_end = self.b.icmp(IntCC::Uge, next_start, end);
                let fin_v = self.b.select(at_end, one8, zero8);
                self.b.store(MemFlags::aligned(1), fin_v, iter_addr, sp.finished_off as i32);
            }
            let start_p = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
            let seg_ptr = self.b.binary(BinaryOp::Iadd, hs_ptr, start_p);
            let seg_end = if sp.inclusive { next_start } else { cur_f };
            let seg_len = self.b.binary(BinaryOp::Isub, seg_end, start);
            let sv = self.construct(ret_ty, some_v, &[V::Pair(seg_ptr, seg_len)])?;
            if let Some(d) = dest {
                self.store(d, sv, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(end_bb);
            self.b.store(MemFlags::aligned(1), one8, iter_addr, sp.finished_off as i32);
            if sp.inclusive {
                let has_rem = self.b.icmp(IntCC::Ult, start, end);
                self.b.brif(has_rem, emit_end_bb, &[], none_bb, &[]);
            } else if sp.terminator {
                let has_rem = self.b.icmp(IntCC::Ult, start, end);
                let allow = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, sp.allow_trailing_off as i32);
                let allow_set = self.b.icmp(IntCC::Ne, allow, zero8);
                let emit_tail = self.b.binary(BinaryOp::Bor, has_rem, allow_set);
                self.b.brif(emit_tail, emit_end_bb, &[], none_bb, &[]);
            } else {
                self.b.jump(emit_end_bb, &[]);
            }

            self.b.switch_to_block(emit_end_bb);
            let start_p2 = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
            let tail_ptr = self.b.binary(BinaryOp::Iadd, hs_ptr, start_p2);
            let tail_len = self.b.binary(BinaryOp::Isub, end, start);
            let sv2 = self.construct(ret_ty, some_v, &[V::Pair(tail_ptr, tail_len)])?;
            if let Some(d) = dest {
                self.store(d, sv2, ret_ty)?;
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
        if let Some(sp) = self.str_split_str_iter_offsets(iter_ty)?
            && sp.reverse
        {
            let dest = self.dest(ret_ty)?;
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let finished = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, sp.finished_off as i32);
            let is_fin = self.b.icmp(IntCC::Ne, finished, zero8);
            let none_bb = self.b.create_block();
            let active_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(is_fin, none_bb, &[], active_bb, &[]);

            self.b.switch_to_block(active_bb);
            let start = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.start_off as i32);
            let end = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.end_off as i32);
            let hptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, sp.haystack_off as i32);
            let nptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, sp.needle_off as i32);
            let nlen = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, (sp.needle_off + 8) as i32);
            let rem_len = self.b.binary(BinaryOp::Isub, end, start);
            let can_match = self.b.icmp(IntCC::Uge, rem_len, nlen);
            let search_init = self.b.create_block();
            let no_match = self.b.create_block();
            self.b.brif(can_match, search_init, &[], no_match, &[]);

            self.b.switch_to_block(search_init);
            let init_pos = self.b.binary(BinaryOp::Isub, end, nlen);
            let pos_var = self.b.declare_var(Type::I64);
            self.b.def_var(pos_var, init_pos);
            let loop_hdr = self.b.create_block();
            let cmp_hdr = self.b.create_block();
            let cmp_body = self.b.create_block();
            let found_bb = self.b.create_block();
            let step_bb = self.b.create_block();
            self.b.jump(loop_hdr, &[]);

            self.b.switch_to_block(loop_hdr);
            let pos = self.b.use_var(pos_var);
            let ci_var = self.b.declare_var(Type::I64);
            self.b.def_var(ci_var, zero64);
            self.b.jump(cmp_hdr, &[]);

            self.b.switch_to_block(cmp_hdr);
            let ci = self.b.use_var(ci_var);
            let ci_lt = self.b.icmp(IntCC::Ult, ci, nlen);
            self.b.brif(ci_lt, cmp_body, &[], found_bb, &[]);

            self.b.switch_to_block(cmp_body);
            let hi = self.b.binary(BinaryOp::Iadd, pos, ci);
            let hi_p = self.b.cast(CastOp::Bitcast, Type::Ptr, hi);
            let hb_ptr = self.b.binary(BinaryOp::Iadd, hptr, hi_p);
            let hb = self.b.load(Type::I8, MemFlags::aligned(1), hb_ptr, 0);
            let ci_p = self.b.cast(CastOp::Bitcast, Type::Ptr, ci);
            let nb_ptr = self.b.binary(BinaryOp::Iadd, nptr, ci_p);
            let nb = self.b.load(Type::I8, MemFlags::aligned(1), nb_ptr, 0);
            let eq = self.b.icmp(IntCC::Eq, hb, nb);
            let ci_next_bb = self.b.create_block();
            self.b.brif(eq, ci_next_bb, &[], step_bb, &[]);

            self.b.switch_to_block(ci_next_bb);
            let ci_nxt = self.b.binary(BinaryOp::Iadd, ci, one64);
            self.b.def_var(ci_var, ci_nxt);
            self.b.jump(cmp_hdr, &[]);

            self.b.switch_to_block(step_bb);
            let at_start = self.b.icmp(IntCC::Eq, pos, start);
            let dec_bb = self.b.create_block();
            self.b.brif(at_start, no_match, &[], dec_bb, &[]);
            self.b.switch_to_block(dec_bb);
            let pos_prev = self.b.binary(BinaryOp::Isub, pos, one64);
            self.b.def_var(pos_var, pos_prev);
            self.b.jump(loop_hdr, &[]);

            self.b.switch_to_block(found_bb);
            let seg_start = self.b.binary(BinaryOp::Iadd, pos, nlen);
            let seg_len = self.b.binary(BinaryOp::Isub, end, seg_start);
            let seg_start_p = self.b.cast(CastOp::Bitcast, Type::Ptr, seg_start);
            let seg_ptr = self.b.binary(BinaryOp::Iadd, hptr, seg_start_p);
            self.b.store(MemFlags::aligned(8), pos, iter_addr, sp.end_off as i32);
            let sv = self.construct(ret_ty, some_v, &[V::Pair(seg_ptr, seg_len)])?;
            if let Some(d) = dest {
                self.store(d, sv, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(no_match);
            self.b.store(MemFlags::aligned(1), one8, iter_addr, sp.finished_off as i32);
            let start_p = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
            let rem_ptr = self.b.binary(BinaryOp::Iadd, hptr, start_p);
            let sv2 = self.construct(ret_ty, some_v, &[V::Pair(rem_ptr, rem_len)])?;
            if let Some(d) = dest {
                self.store(d, sv2, ret_ty)?;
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
        let (split_str_offs, split_str_count_off) = if let Some((sp, co)) = self.str_splitn_str_iter_offsets(iter_ty)? {
            (Some(sp), Some(co))
        } else {
            (self.str_split_str_iter_offsets(iter_ty)?, None)
        };
        if let Some(sp) = split_str_offs {
            let dest = self.dest(ret_ty)?;
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let zero32 = self.b.iconst(Type::I32, 0);
            let memcmp = self.ctx.get_or_declare_func(
                self.module,
                "memcmp",
                Signature::new(&[Type::Ptr, Type::Ptr, Type::I64], &[Type::I32]),
                Linkage::Import,
                Visibility::Default,
            );
            let finished = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, sp.finished_off as i32);
            let is_fin = self.b.icmp(IntCC::Ne, finished, zero8);
            let search_init = self.b.create_block();
            let scan_hdr = self.b.create_block();
            let scan_body = self.b.create_block();
            let scan_step = self.b.create_block();
            let match_bb = self.b.create_block();
            let end_bb = self.b.create_block();
            let emit_end_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            let mut last_piece = None;
            if let Some(count_off) = split_str_count_off {
                let active_bb = self.b.create_block();
                let cnt = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, count_off as i32);
                let cnt_zero = self.b.icmp(IntCC::Eq, cnt, zero64);
                let stop = self.b.binary(BinaryOp::Bor, cnt_zero, is_fin);
                self.b.brif(stop, none_bb, &[], active_bb, &[]);
                self.b.switch_to_block(active_bb);
                let ncnt = self.b.binary(BinaryOp::Isub, cnt, one64);
                self.b.store(MemFlags::aligned(8), ncnt, iter_addr, count_off as i32);
                last_piece = Some(self.b.icmp(IntCC::Eq, ncnt, zero64));
                self.b.jump(search_init, &[]);
            } else {
                self.b.brif(is_fin, none_bb, &[], search_init, &[]);
            }

            self.b.switch_to_block(search_init);
            let hs_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, sp.haystack_off as i32);
            let start = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.start_off as i32);
            let end = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.end_off as i32);
            let nd_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, sp.needle_off as i32);
            let nd_len = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, (sp.needle_off + 8) as i32);
            let f_var = self.b.declare_var(Type::I64);
            self.b.def_var(f_var, start);
            if let Some(last) = last_piece {
                self.b.brif(last, end_bb, &[], scan_hdr, &[]);
            } else {
                self.b.jump(scan_hdr, &[]);
            }

            self.b.switch_to_block(scan_hdr);
            let cur_f = self.b.use_var(f_var);
            let end_of_pat = self.b.binary(BinaryOp::Iadd, cur_f, nd_len);
            let in_bounds = self.b.icmp(IntCC::Ule, end_of_pat, end);
            let nd_nz = self.b.icmp(IntCC::Ne, nd_len, zero64);
            let can_scan = self.b.binary(BinaryOp::Band, in_bounds, nd_nz);
            self.b.brif(can_scan, scan_body, &[], end_bb, &[]);

            self.b.switch_to_block(scan_body);
            let fp = self.b.cast(CastOp::Bitcast, Type::Ptr, cur_f);
            let at = self.b.binary(BinaryOp::Iadd, hs_ptr, fp);
            let c = self.b.call(memcmp, &[at, nd_ptr, nd_len], &[Type::I32])[0];
            let eq = self.b.icmp(IntCC::Eq, c, zero32);
            self.b.brif(eq, match_bb, &[], scan_step, &[]);

            self.b.switch_to_block(scan_step);
            let nf = self.b.binary(BinaryOp::Iadd, cur_f, one64);
            self.b.def_var(f_var, nf);
            self.b.jump(scan_hdr, &[]);

            self.b.switch_to_block(match_bb);
            let next_start = self.b.binary(BinaryOp::Iadd, cur_f, nd_len);
            self.b.store(MemFlags::aligned(8), next_start, iter_addr, sp.start_off as i32);
            let seg_end = if sp.inclusive {
                let at_end = self.b.icmp(IntCC::Uge, next_start, end);
                let fv = self.b.select(at_end, one8, zero8);
                self.b.store(MemFlags::aligned(1), fv, iter_addr, sp.finished_off as i32);
                next_start
            } else {
                cur_f
            };
            let sp_p = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
            let slice_ptr = self.b.binary(BinaryOp::Iadd, hs_ptr, sp_p);
            let slice_len = self.b.binary(BinaryOp::Isub, seg_end, start);
            let sval = self.construct(ret_ty, some_v, &[V::Pair(slice_ptr, slice_len)])?;
            if let Some(d) = dest {
                self.store(d, sval, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(end_bb);
            self.b.store(MemFlags::aligned(1), one8, iter_addr, sp.finished_off as i32);
            self.b.store(MemFlags::aligned(8), end, iter_addr, sp.start_off as i32);
            if sp.inclusive {
                let has_tail = self.b.icmp(IntCC::Ult, start, end);
                self.b.brif(has_tail, emit_end_bb, &[], none_bb, &[]);
            } else {
                self.b.jump(emit_end_bb, &[]);
            }

            self.b.switch_to_block(emit_end_bb);
            let sp_p = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
            let tail_ptr = self.b.binary(BinaryOp::Iadd, hs_ptr, sp_p);
            let tail_len = self.b.binary(BinaryOp::Isub, end, start);
            let tval = self.construct(ret_ty, some_v, &[V::Pair(tail_ptr, tail_len)])?;
            if let Some(d) = dest {
                self.store(d, tval, ret_ty)?;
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
        if let Some(sp) = self.str_split_char_arr_iter_offsets(iter_ty)? {
            let reverse = self.world.path_eq(self.world.tys.a(iter_ty), "core::str::iter::RSplit");
            let dest = self.dest(ret_ty)?;
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let four64 = self.b.iconst(Type::I64, 4);
            let finished = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, sp.finished_off as i32);
            let is_fin = self.b.icmp(IntCC::Ne, finished, zero8);
            let search_init = self.b.create_block();
            let scan_hdr = self.b.create_block();
            let scan_body = self.b.create_block();
            let arr_hdr = self.b.create_block();
            let arr_body = self.b.create_block();
            let arr_step = self.b.create_block();
            let scan_step = self.b.create_block();
            let match_bb = self.b.create_block();
            let end_bb = self.b.create_block();
            let emit_end_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(is_fin, none_bb, &[], search_init, &[]);

            self.b.switch_to_block(search_init);
            let hs_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, sp.haystack_off as i32);
            let start = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.start_off as i32);
            let end = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.end_off as i32);
            let arr_ptr = self.ptr_add(iter_addr, sp.char_eq_off);
            let arr_len = self.b.iconst(Type::I64, sp.arr_len as u128);
            let f_var = self.b.declare_var(Type::I64);
            let w_var = self.b.declare_var(Type::I64);
            let ch_var = self.b.declare_var(Type::I32);
            self.b.def_var(f_var, if reverse { end } else { start });
            self.b.jump(scan_hdr, &[]);

            self.b.switch_to_block(scan_hdr);
            let cur_f = self.b.use_var(f_var);
            let more = if reverse {
                self.b.icmp(IntCC::Ugt, cur_f, start)
            } else {
                self.b.icmp(IntCC::Ult, cur_f, end)
            };
            self.b.brif(more, scan_body, &[], end_bb, &[]);

            self.b.switch_to_block(scan_body);
            let (ch, next) = if reverse {
                let (prev, ch) = self.emit_decode_utf8_char_back(hs_ptr, cur_f);
                (ch, prev)
            } else {
                let fp = self.b.cast(CastOp::Bitcast, Type::Ptr, cur_f);
                let p0 = self.b.binary(BinaryOp::Iadd, hs_ptr, fp);
                let (ch, width) = self.emit_decode_utf8_char(p0);
                (ch, self.b.binary(BinaryOp::Iadd, cur_f, width))
            };
            self.b.def_var(ch_var, ch);
            self.b.def_var(w_var, next);
            let k_var = self.b.declare_var(Type::I64);
            self.b.def_var(k_var, zero64);
            self.b.jump(arr_hdr, &[]);

            self.b.switch_to_block(arr_hdr);
            let k = self.b.use_var(k_var);
            let k_more = self.b.icmp(IntCC::Ult, k, arr_len);
            self.b.brif(k_more, arr_body, &[], scan_step, &[]);

            self.b.switch_to_block(arr_body);
            let off = self.b.binary(BinaryOp::Imul, k, four64);
            let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
            let ep = self.b.binary(BinaryOp::Iadd, arr_ptr, off_p);
            let ec = self.b.load(Type::I32, MemFlags::aligned(4), ep, 0);
            let cur_ch = self.b.use_var(ch_var);
            let eq = self.b.icmp(IntCC::Eq, cur_ch, ec);
            self.b.brif(eq, match_bb, &[], arr_step, &[]);

            self.b.switch_to_block(arr_step);
            let nk = self.b.binary(BinaryOp::Iadd, k, one64);
            self.b.def_var(k_var, nk);
            self.b.jump(arr_hdr, &[]);

            self.b.switch_to_block(scan_step);
            let next = self.b.use_var(w_var);
            self.b.def_var(f_var, next);
            self.b.jump(scan_hdr, &[]);

            self.b.switch_to_block(match_bb);
            let next = self.b.use_var(w_var);
            let (seg_start, seg_end) = if reverse {
                self.b.store(MemFlags::aligned(8), next, iter_addr, sp.end_off as i32);
                (cur_f, end)
            } else {
                self.b.store(MemFlags::aligned(8), next, iter_addr, sp.start_off as i32);
                if sp.inclusive {
                    let at_end = self.b.icmp(IntCC::Uge, next, end);
                    let fv = self.b.select(at_end, one8, zero8);
                    self.b.store(MemFlags::aligned(1), fv, iter_addr, sp.finished_off as i32);
                }
                (start, if sp.inclusive { next } else { cur_f })
            };
            let sp_p = self.b.cast(CastOp::Bitcast, Type::Ptr, seg_start);
            let slice_ptr = self.b.binary(BinaryOp::Iadd, hs_ptr, sp_p);
            let slice_len = self.b.binary(BinaryOp::Isub, seg_end, seg_start);
            let sval = self.construct(ret_ty, some_v, &[V::Pair(slice_ptr, slice_len)])?;
            if let Some(d) = dest {
                self.store(d, sval, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(end_bb);
            self.b.store(MemFlags::aligned(1), one8, iter_addr, sp.finished_off as i32);
            self.b.store(MemFlags::aligned(8), end, iter_addr, sp.start_off as i32);
            if sp.inclusive {
                let has_tail = self.b.icmp(IntCC::Ult, start, end);
                self.b.brif(has_tail, emit_end_bb, &[], none_bb, &[]);
            } else {
                self.b.jump(emit_end_bb, &[]);
            }

            self.b.switch_to_block(emit_end_bb);
            let sp_p = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
            let tail_ptr = self.b.binary(BinaryOp::Iadd, hs_ptr, sp_p);
            let tail_len = self.b.binary(BinaryOp::Isub, end, start);
            let tval = self.construct(ret_ty, some_v, &[V::Pair(tail_ptr, tail_len)])?;
            if let Some(d) = dest {
                self.store(d, tval, ret_ty)?;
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
        if let Some(sp) = self.str_match_indices_char_iter_offsets(iter_ty)? {
            let sr = self.world.tys.reference(Tys::STR, false);
            let tup_ty = self.world.tys.tuple(&[Tys::USIZE, sr]);
            let dest = self.dest(ret_ty)?;
            let zero32 = self.b.iconst(Type::I32, 0);
            let memcmp = self.ctx.get_or_declare_func(
                self.module,
                "memcmp",
                Signature::new(&[Type::Ptr, Type::Ptr, Type::I64], &[Type::I32]),
                Linkage::Import,
                Visibility::Default,
            );
            let hs_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, sp.haystack_off as i32);
            let reverse = self.world.name(self.world.tys.a(iter_ty)) == "RMatchIndices";
            let (cursor_off, limit_off) = if reverse {
                (sp.finger_back_off, sp.finger_off)
            } else {
                (sp.finger_off, sp.finger_back_off)
            };
            let limit = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, limit_off as i32);
            let finger0 = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, cursor_off as i32);
            let nd_len8 = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, sp.utf8_size_off as i32);
            let nd_len = self.b.cast(CastOp::Zext, Type::I64, nd_len8);
            let nd_ptr = self.ptr_add(iter_addr, sp.utf8_encoded_off);
            let f_var = self.b.declare_var(Type::I64);
            self.b.def_var(f_var, finger0);
            let scan_hdr = self.b.create_block();
            let scan_body = self.b.create_block();
            let scan_step = self.b.create_block();
            let match_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.jump(scan_hdr, &[]);

            self.b.switch_to_block(scan_hdr);
            let cur_f = self.b.use_var(f_var);
            let (start, advance, in_bounds) = if reverse {
                let left = self.b.binary(BinaryOp::Isub, cur_f, limit);
                let start = self.b.binary(BinaryOp::Isub, cur_f, nd_len);
                (start, start, self.b.icmp(IntCC::Uge, left, nd_len))
            } else {
                let end = self.b.binary(BinaryOp::Iadd, cur_f, nd_len);
                (cur_f, end, self.b.icmp(IntCC::Ule, end, limit))
            };
            self.b.brif(in_bounds, scan_body, &[], none_bb, &[]);

            self.b.switch_to_block(scan_body);
            let fp = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
            let cur_ptr = self.b.binary(BinaryOp::Iadd, hs_ptr, fp);
            let cmp = self.b.call(memcmp, &[cur_ptr, nd_ptr, nd_len], &[Type::I32])[0];
            let eq = self.b.icmp(IntCC::Eq, cmp, zero32);
            self.b.brif(eq, match_bb, &[], scan_step, &[]);

            self.b.switch_to_block(scan_step);
            let one64 = self.b.iconst(Type::I64, 1);
            let next_f = self.b.binary(if reverse { BinaryOp::Isub } else { BinaryOp::Iadd }, cur_f, one64);
            self.b.def_var(f_var, next_f);
            self.b.jump(scan_hdr, &[]);

            self.b.switch_to_block(match_bb);
            self.b.store(MemFlags::aligned(8), advance, iter_addr, cursor_off as i32);
            let tup = self.construct(tup_ty, NONE, &[V::Scalar(start), V::Pair(cur_ptr, nd_len)])?;
            let sv = self.construct(ret_ty, some_v, &[tup])?;
            if let Some(d) = dest {
                self.store(d, sv, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(none_bb);
            self.b.store(MemFlags::aligned(8), limit, iter_addr, cursor_off as i32);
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

        if let Some(mi) = self.str_match_indices_iter_offsets(iter_ty)? {
            let sr = self.world.tys.reference(Tys::STR, false);
            let tup_ty = self.world.tys.tuple(&[Tys::USIZE, sr]);
            let dest = self.dest(ret_ty)?;
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let zero32 = self.b.iconst(Type::I32, 0);
            let memcmp = self.ctx.get_or_declare_func(
                self.module,
                "memcmp",
                Signature::new(&[Type::Ptr, Type::Ptr, Type::I64], &[Type::I32]),
                Linkage::Import,
                Visibility::Default,
            );
            let hs_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, mi.haystack_off as i32);
            let hs_len = self
                .b
                .load(Type::I64, MemFlags::aligned(8), iter_addr, (mi.haystack_off + 8) as i32);
            let nd_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, mi.needle_off as i32);
            let nd_len = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, (mi.needle_off + 8) as i32);
            let pos0 = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, mi.pos_off as i32);
            let empty_nd_bb = self.b.create_block();
            let empty_step_bb = self.b.create_block();
            let empty_emit_bb = self.b.create_block();
            let scan_hdr = self.b.create_block();
            let scan_body = self.b.create_block();
            let scan_step = self.b.create_block();
            let match_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            let f_var = self.b.declare_var(Type::I64);
            self.b.def_var(f_var, pos0);
            let nd_empty = self.b.icmp(IntCC::Eq, nd_len, zero64);
            self.b.brif(nd_empty, empty_nd_bb, &[], scan_hdr, &[]);

            self.b.switch_to_block(empty_nd_bb);
            let valid_empty = self.b.icmp(IntCC::Ule, pos0, hs_len);
            self.b.brif(valid_empty, empty_step_bb, &[], none_bb, &[]);

            self.b.switch_to_block(empty_step_bb);
            let next_empty_var = self.b.declare_var(Type::I64);
            let at_end = self.b.icmp(IntCC::Eq, pos0, hs_len);
            let plus1 = self.b.binary(BinaryOp::Iadd, hs_len, one64);
            self.b.def_var(next_empty_var, plus1);
            let adv_bb = self.b.create_block();
            self.b.brif(at_end, empty_emit_bb, &[], adv_bb, &[]);

            self.b.switch_to_block(adv_bb);
            let pp = self.b.cast(CastOp::Bitcast, Type::Ptr, pos0);
            let p0 = self.b.binary(BinaryOp::Iadd, hs_ptr, pp);
            let (_, w) = self.emit_decode_utf8_char(p0);
            let np = self.b.binary(BinaryOp::Iadd, pos0, w);
            self.b.def_var(next_empty_var, np);
            self.b.jump(empty_emit_bb, &[]);

            self.b.switch_to_block(empty_emit_bb);
            let ne = self.b.use_var(next_empty_var);
            self.b.store(MemFlags::aligned(8), ne, iter_addr, mi.pos_off as i32);
            let pp = self.b.cast(CastOp::Bitcast, Type::Ptr, pos0);
            let mp = self.b.binary(BinaryOp::Iadd, hs_ptr, pp);
            let tup = self.construct(tup_ty, NONE, &[V::Scalar(pos0), V::Pair(mp, zero64)])?;
            let sv = self.construct(ret_ty, some_v, &[tup])?;
            if let Some(d) = dest {
                self.store(d, sv, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(scan_hdr);
            let cur_f = self.b.use_var(f_var);
            let end_of_pat = self.b.binary(BinaryOp::Iadd, cur_f, nd_len);
            let in_bounds = self.b.icmp(IntCC::Ule, end_of_pat, hs_len);
            self.b.brif(in_bounds, scan_body, &[], none_bb, &[]);

            self.b.switch_to_block(scan_body);
            let fp = self.b.cast(CastOp::Bitcast, Type::Ptr, cur_f);
            let at = self.b.binary(BinaryOp::Iadd, hs_ptr, fp);
            let c = self.b.call(memcmp, &[at, nd_ptr, nd_len], &[Type::I32])[0];
            let eq = self.b.icmp(IntCC::Eq, c, zero32);
            self.b.brif(eq, match_bb, &[], scan_step, &[]);

            self.b.switch_to_block(scan_step);
            let nf = self.b.binary(BinaryOp::Iadd, cur_f, one64);
            self.b.def_var(f_var, nf);
            self.b.jump(scan_hdr, &[]);

            self.b.switch_to_block(match_bb);
            let next_pos = self.b.binary(BinaryOp::Iadd, cur_f, nd_len);
            self.b.store(MemFlags::aligned(8), next_pos, iter_addr, mi.pos_off as i32);
            let fp = self.b.cast(CastOp::Bitcast, Type::Ptr, cur_f);
            let mp = self.b.binary(BinaryOp::Iadd, hs_ptr, fp);
            let tup = self.construct(tup_ty, NONE, &[V::Scalar(cur_f), V::Pair(mp, nd_len)])?;
            let sv = self.construct(ret_ty, some_v, &[tup])?;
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
        if let Some((inner_off, inner_ty, flag_off, pred_off, pred_ty)) = self.while_iter_offsets(iter_ty)?
            && let Some(item_ty) = self.iter_item_ty(inner_ty)?
            && self.world.tys.args_of(ret_ty) == [item_ty]
            && matches!(self.world.tys.kind(pred_ty), K::Closure | K::FnPtr | K::FnDef)
        {
            let inner_addr = self.ptr_add(iter_addr, inner_off);
            let pred_addr = self.ptr_add(iter_addr, pred_off);
            let dest = self.dest(ret_ty)?;
            let item_ref_ty = self.world.tys.reference(item_ty, false);
            let one8 = self.b.iconst(Type::I8, 1);
            let loop_bb = self.b.create_block();
            let got_bb = self.b.create_block();
            let check_pred_bb = self.b.create_block();
            let skip_bb = self.b.create_block();
            let emit_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            let take = self
                .world
                .path_eq(self.world.tys.a(iter_ty), "core::iter::adapters::take_while::TakeWhile");
            if take {
                let done = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, flag_off as i32);
                self.b.brif(done, none_bb, &[], loop_bb, &[]);
            } else {
                self.b.jump(loop_bb, &[]);
            }
            self.b.switch_to_block(loop_bb);
            let Some(iv) = self.emit_iter_next(inner_addr, inner_ty, ret_ty, expr)? else {
                return Ok(None);
            };
            if !self.dead() {
                let ip = self.spill(iv, ret_ty)?;
                let Some(is_some) = self.variant_test(ip, ret_ty, some_v)? else {
                    return Ok(None);
                };
                self.b.brif(is_some, got_bb, &[], none_bb, &[]);

                self.b.switch_to_block(got_bb);
                if take {
                    self.b.jump(check_pred_bb, &[]);
                } else {
                    let flag = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, flag_off as i32);
                    self.b.brif(flag, emit_bb, &[], check_pred_bb, &[]);
                }

                self.b.switch_to_block(check_pred_bb);
                let item_p = self.project_field_any(ip, ret_ty, some_v, 0, expr)?;
                let item_a = self.place_addr(item_p, item_ty, expr)?;
                let arg = (V::Scalar(item_a), item_ref_ty);
                let keep_skip = match self.world.tys.kind(pred_ty) {
                    K::Closure => self.call_closure_place(Place::Mem(pred_addr, None), pred_ty, &[arg], expr)?,
                    K::FnPtr => {
                        let fv = self.read(Place::Mem(pred_addr, None), pred_ty)?;
                        self.call_fn_ptr_values(fv, pred_ty, &[arg], Tys::BOOL, expr)?
                    }
                    K::FnDef => {
                        let fdef = self.world.tys.a(pred_ty);
                        let fargs = self.world.tys.args_small(pred_ty);
                        if let Some(v) = self.try_lower_std_call(fdef, &[arg], Tys::BOOL, expr)? {
                            v
                        } else {
                            let fargs_ty = self.world.tys.tuple(&fargs);
                            let abi = self.abi_for(fdef, fargs_ty, expr)?;
                            self.call_args(&abi, &[arg], Tys::BOOL)?
                        }
                    }
                    _ => unreachable!(),
                };
                if !self.dead() {
                    let ks = self.scalar(keep_skip, Tys::BOOL)?;
                    let set_done_bb = self.b.create_block();
                    self.b.brif(ks, if take { emit_bb } else { skip_bb }, &[], set_done_bb, &[]);
                    self.b.switch_to_block(set_done_bb);
                    self.b.store(MemFlags::aligned(1), one8, iter_addr, flag_off as i32);
                    self.b.jump(if take { skip_bb } else { emit_bb }, &[]);
                }

                self.b.switch_to_block(skip_bb);
                if self.needs_drop(item_ty)? {
                    self.drop_glue(item_a, item_ty, None)?;
                }
                if !self.dead() {
                    self.b.jump(if take { none_bb } else { loop_bb }, &[]);
                }

                self.b.switch_to_block(emit_bb);
                let ev = self.read(ip, ret_ty)?;
                if let Some(d) = dest {
                    self.store(d, ev, ret_ty)?;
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
        if self.vec_deque_drain_offsets(iter_ty)?.is_some() {
            return self.emit_deque_drain_step(iter_addr, iter_ty, ret_ty, (some_v, none_v), false);
        }
        if let Some((v_off, fin_off)) = self.str_split_ascii_ws_offsets(iter_ty)? {
            let v_addr = self.ptr_add(iter_addr, v_off);
            let cur_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), v_addr, 0);
            let cur_len = self.b.load(Type::I64, MemFlags::aligned(8), v_addr, 8);
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let one8 = self.b.iconst(Type::I8, 1);
            let c_sp = self.b.iconst(Type::I8, 0x20);
            let c_tab = self.b.iconst(Type::I8, 0x09);
            let c_nl = self.b.iconst(Type::I8, 0x0a);
            let c_ff = self.b.iconst(Type::I8, 0x0c);
            let c_cr = self.b.iconst(Type::I8, 0x0d);
            let s_var = self.b.declare_var(Type::I64);
            self.b.def_var(s_var, zero64);
            let dest = self.dest(ret_ty)?;
            let skip_hdr = self.b.create_block();
            let skip_body = self.b.create_block();
            let skip_inc = self.b.create_block();
            let scan_init = self.b.create_block();
            let scan_hdr = self.b.create_block();
            let scan_body = self.b.create_block();
            let scan_inc = self.b.create_block();
            let emit_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.jump(skip_hdr, &[]);

            self.b.switch_to_block(skip_hdr);
            let s = self.b.use_var(s_var);
            let more_s = self.b.icmp(IntCC::Ult, s, cur_len);
            self.b.brif(more_s, skip_body, &[], none_bb, &[]);

            self.b.switch_to_block(skip_body);
            let sp = self.b.cast(CastOp::Bitcast, Type::Ptr, s);
            let bp = self.b.binary(BinaryOp::Iadd, cur_ptr, sp);
            let ch = self.b.load(Type::I8, MemFlags::aligned(1), bp, 0);
            let m0 = self.b.icmp(IntCC::Eq, ch, c_sp);
            let m1 = self.b.icmp(IntCC::Eq, ch, c_tab);
            let m2 = self.b.icmp(IntCC::Eq, ch, c_nl);
            let m3 = self.b.icmp(IntCC::Eq, ch, c_ff);
            let m4 = self.b.icmp(IntCC::Eq, ch, c_cr);
            let w0 = self.b.binary(BinaryOp::Bor, m0, m1);
            let w1 = self.b.binary(BinaryOp::Bor, m2, m3);
            let w2 = self.b.binary(BinaryOp::Bor, w0, w1);
            let is_ws = self.b.binary(BinaryOp::Bor, w2, m4);
            self.b.brif(is_ws, skip_inc, &[], scan_init, &[]);

            self.b.switch_to_block(skip_inc);
            let ns = self.b.binary(BinaryOp::Iadd, s, one64);
            self.b.def_var(s_var, ns);
            self.b.jump(skip_hdr, &[]);

            self.b.switch_to_block(scan_init);
            let e_var = self.b.declare_var(Type::I64);
            let s0 = self.b.use_var(s_var);
            self.b.def_var(e_var, s0);
            self.b.jump(scan_hdr, &[]);

            self.b.switch_to_block(scan_hdr);
            let e = self.b.use_var(e_var);
            let more_e = self.b.icmp(IntCC::Ult, e, cur_len);
            self.b.brif(more_e, scan_body, &[], emit_bb, &[]);

            self.b.switch_to_block(scan_body);
            let ep = self.b.cast(CastOp::Bitcast, Type::Ptr, e);
            let ebp = self.b.binary(BinaryOp::Iadd, cur_ptr, ep);
            let ech = self.b.load(Type::I8, MemFlags::aligned(1), ebp, 0);
            let em0 = self.b.icmp(IntCC::Eq, ech, c_sp);
            let em1 = self.b.icmp(IntCC::Eq, ech, c_tab);
            let em2 = self.b.icmp(IntCC::Eq, ech, c_nl);
            let em3 = self.b.icmp(IntCC::Eq, ech, c_ff);
            let em4 = self.b.icmp(IntCC::Eq, ech, c_cr);
            let ew0 = self.b.binary(BinaryOp::Bor, em0, em1);
            let ew1 = self.b.binary(BinaryOp::Bor, em2, em3);
            let ew2 = self.b.binary(BinaryOp::Bor, ew0, ew1);
            let eis_ws = self.b.binary(BinaryOp::Bor, ew2, em4);
            self.b.brif(eis_ws, emit_bb, &[], scan_inc, &[]);

            self.b.switch_to_block(scan_inc);
            let ne = self.b.binary(BinaryOp::Iadd, e, one64);
            self.b.def_var(e_var, ne);
            self.b.jump(scan_hdr, &[]);

            self.b.switch_to_block(emit_bb);
            let fs = self.b.use_var(s_var);
            let fe = self.b.use_var(e_var);
            let wlen = self.b.binary(BinaryOp::Isub, fe, fs);
            let fsp = self.b.cast(CastOp::Bitcast, Type::Ptr, fs);
            let wptr = self.b.binary(BinaryOp::Iadd, cur_ptr, fsp);
            let fep = self.b.cast(CastOp::Bitcast, Type::Ptr, fe);
            let nptr = self.b.binary(BinaryOp::Iadd, cur_ptr, fep);
            let nlen = self.b.binary(BinaryOp::Isub, cur_len, fe);
            self.b.store(MemFlags::aligned(8), nptr, v_addr, 0);
            self.b.store(MemFlags::aligned(8), nlen, v_addr, 8);
            let sv = self.construct(ret_ty, some_v, &[V::Pair(wptr, wlen)])?;
            if let Some(d) = dest {
                self.store(d, sv, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(none_bb);
            self.b.store(MemFlags::aligned(8), zero64, v_addr, 8);
            self.b.store(MemFlags::aligned(1), one8, iter_addr, fin_off as i32);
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
        if self.world.tys.kind(iter_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(iter_ty)) == "core::str::iter::EncodeUtf16"
            && let Some((ch_off, ch_ty)) = self.field_offset_by_name(iter_ty, "chars")?
            && let Some((ex_off, _)) = self.field_offset_by_name(iter_ty, "extra")?
            && let Some(ch_offs) = self.chars_iter_offsets(ch_ty)?
        {
            let ex = self.b.load(Type::I16, MemFlags::aligned(2), iter_addr, ex_off as i32);
            let zero16 = self.b.iconst(Type::I16, 0);
            let has_ex = self.b.icmp(IntCC::Ne, ex, zero16);
            let dest = self.dest(ret_ty)?;
            let ex_bb = self.b.create_block();
            let next_bb = self.b.create_block();
            let dec_bb = self.b.create_block();
            let bmp_bb = self.b.create_block();
            let sur_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(has_ex, ex_bb, &[], next_bb, &[]);

            self.b.switch_to_block(ex_bb);
            self.b.store(MemFlags::aligned(2), zero16, iter_addr, ex_off as i32);
            let sv_ex = self.construct(ret_ty, some_v, &[V::Scalar(ex)])?;
            if let Some(d) = dest {
                self.store(d, sv_ex, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(next_bb);
            let ptr = self
                .b
                .load(Type::Ptr, MemFlags::aligned(8), iter_addr, (ch_off + ch_offs.ptr_off) as i32);
            let end = self
                .b
                .load(Type::Ptr, MemFlags::aligned(8), iter_addr, (ch_off + ch_offs.end_off) as i32);
            let empty = self.b.icmp(IntCC::Eq, ptr, end);
            self.b.brif(empty, none_bb, &[], dec_bb, &[]);

            self.b.switch_to_block(dec_bb);
            let (ch_val, w) = self.emit_decode_utf8_char(ptr);
            let wp = self.b.cast(CastOp::Bitcast, Type::Ptr, w);
            let nptr = self.b.binary(BinaryOp::Iadd, ptr, wp);
            self.b
                .store(MemFlags::aligned(8), nptr, iter_addr, (ch_off + ch_offs.ptr_off) as i32);
            let c10000 = self.b.iconst(Type::I32, 0x10000);
            let is_bmp = self.b.icmp(IntCC::Ult, ch_val, c10000);
            self.b.brif(is_bmp, bmp_bb, &[], sur_bb, &[]);

            self.b.switch_to_block(bmp_bb);
            let u16_bmp = self.b.cast(CastOp::Trunc, Type::I16, ch_val);
            let sv_bmp = self.construct(ret_ty, some_v, &[V::Scalar(u16_bmp)])?;
            if let Some(d) = dest {
                self.store(d, sv_bmp, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(sur_bb);
            let adj = self.b.binary(BinaryOp::Isub, ch_val, c10000);
            let s10 = self.b.iconst(Type::I32, 10);
            let m3ff = self.b.iconst(Type::I32, 0x3ff);
            let hi_sh = self.b.binary(BinaryOp::Ushr, adj, s10);
            let d800 = self.b.iconst(Type::I32, 0xd800);
            let dc00 = self.b.iconst(Type::I32, 0xdc00);
            let hi32 = self.b.binary(BinaryOp::Bor, hi_sh, d800);
            let lo_m = self.b.binary(BinaryOp::Band, adj, m3ff);
            let lo32 = self.b.binary(BinaryOp::Bor, lo_m, dc00);
            let hi16 = self.b.cast(CastOp::Trunc, Type::I16, hi32);
            let lo16 = self.b.cast(CastOp::Trunc, Type::I16, lo32);
            self.b.store(MemFlags::aligned(2), lo16, iter_addr, ex_off as i32);
            let sv_sur = self.construct(ret_ty, some_v, &[V::Scalar(hi16)])?;
            if let Some(d) = dest {
                self.store(d, sv_sur, ret_ty)?;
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
        if self.world.tys.kind(iter_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(iter_ty)) == "core::char::decode::DecodeUtf16"
            && let Some((in_off, in_ty)) = self.field_offset_by_name(iter_ty, "iter")?
            && let Some((buf_off, buf_ty)) = self.field_offset_by_name(iter_ty, "buf")?
            && let Some(res_def) = self.world.prelude_def("Result", true)
            && let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok")
            && let Some(err_v) = self.adt_variant_by_name(res_def, "Err")
            && self.world.tys.args_of(ret_ty).len() == 1
        {
            let res_ty = self.world.tys.arg(ret_ty, 0);
            let err_ty = self.world.tys.arg(res_ty, 1);
            let u16_ty = Ty(K::U16 as u32);
            let opt_u16_ty = self.world.tys.adt(opt_def, &[u16_ty]);
            if buf_ty == opt_u16_ty {
                let in_addr = self.ptr_add(iter_addr, in_off);
                let buf_addr = self.ptr_add(iter_addr, buf_off);
                let dest = self.dest(ret_ty)?;
                let u_var = self.b.declare_var(Type::I16);
                let have_buf_bb = self.b.create_block();
                let pull1_bb = self.b.create_block();
                let got1_bb = self.b.create_block();
                let check_u_bb = self.b.create_block();
                let high_sur_bb = self.b.create_block();
                let check_u2_bb = self.b.create_block();
                let pair_ok_bb = self.b.create_block();
                let pair_bad_bb = self.b.create_block();
                let err_bb = self.b.create_block();
                let ok_ch_bb = self.b.create_block();
                let none_bb = self.b.create_block();
                let join = self.b.create_block();
                let ch_var = self.b.declare_var(Type::I32);
                let err_u_var = self.b.declare_var(Type::I16);

                let buf_place = Place::Mem(buf_addr, None);
                if let Some(has_buf) = self.variant_test(buf_place, opt_u16_ty, some_v)? {
                    self.b.brif(has_buf, have_buf_bb, &[], pull1_bb, &[]);

                    self.b.switch_to_block(have_buf_bb);
                    let bp = self.project_field_any(buf_place, opt_u16_ty, some_v, 0, expr)?;
                    let bv = self.read(bp, u16_ty)?;
                    let bu = self.scalar(bv, u16_ty)?;
                    let bnone = self.construct(opt_u16_ty, none_v, &[])?;
                    self.store(buf_place, bnone, opt_u16_ty)?;
                    self.b.def_var(u_var, bu);
                    self.b.jump(check_u_bb, &[]);

                    self.b.switch_to_block(pull1_bb);
                    let Some(n1) = self.emit_iter_next(in_addr, in_ty, opt_u16_ty, expr)? else {
                        return Ok(None);
                    };
                    let n1p = self.spill(n1, opt_u16_ty)?;
                    let Some(is_s1) = self.variant_test(n1p, opt_u16_ty, some_v)? else {
                        return Ok(None);
                    };
                    self.b.brif(is_s1, got1_bb, &[], none_bb, &[]);

                    self.b.switch_to_block(got1_bb);
                    let f1 = self.project_field_any(n1p, opt_u16_ty, some_v, 0, expr)?;
                    let v1 = self.read(f1, u16_ty)?;
                    let s1 = self.scalar(v1, u16_ty)?;
                    self.b.def_var(u_var, s1);
                    self.b.jump(check_u_bb, &[]);

                    self.b.switch_to_block(check_u_bb);
                    let u = self.b.use_var(u_var);
                    let u32_v = self.b.cast(CastOp::Zext, Type::I32, u);
                    let cd800 = self.b.iconst(Type::I32, 0xd800);
                    let cdc00 = self.b.iconst(Type::I32, 0xdc00);
                    let ce000 = self.b.iconst(Type::I32, 0xe000);
                    let is_lt_d8 = self.b.icmp(IntCC::Ult, u32_v, cd800);
                    let is_ge_e0 = self.b.icmp(IntCC::Uge, u32_v, ce000);
                    let is_bmp = self.b.binary(BinaryOp::Bor, is_lt_d8, is_ge_e0);
                    let not_bmp_bb = self.b.create_block();
                    self.b.def_var(ch_var, u32_v);
                    self.b.brif(is_bmp, ok_ch_bb, &[], not_bmp_bb, &[]);

                    self.b.switch_to_block(not_bmp_bb);
                    let is_hi = self.b.icmp(IntCC::Ult, u32_v, cdc00);
                    self.b.def_var(err_u_var, u);
                    self.b.brif(is_hi, high_sur_bb, &[], err_bb, &[]);

                    self.b.switch_to_block(high_sur_bb);
                    let Some(n2) = self.emit_iter_next(in_addr, in_ty, opt_u16_ty, expr)? else {
                        return Ok(None);
                    };
                    let n2p = self.spill(n2, opt_u16_ty)?;
                    let Some(is_s2) = self.variant_test(n2p, opt_u16_ty, some_v)? else {
                        return Ok(None);
                    };
                    self.b.brif(is_s2, check_u2_bb, &[], err_bb, &[]);

                    self.b.switch_to_block(check_u2_bb);
                    let f2 = self.project_field_any(n2p, opt_u16_ty, some_v, 0, expr)?;
                    let v2 = self.read(f2, u16_ty)?;
                    let u2 = self.scalar(v2, u16_ty)?;
                    let u2_32 = self.b.cast(CastOp::Zext, Type::I32, u2);
                    let ge_dc = self.b.icmp(IntCC::Uge, u2_32, cdc00);
                    let lt_e0 = self.b.icmp(IntCC::Ult, u2_32, ce000);
                    let is_lo = self.b.binary(BinaryOp::Band, ge_dc, lt_e0);
                    self.b.brif(is_lo, pair_ok_bb, &[], pair_bad_bb, &[]);

                    self.b.switch_to_block(pair_ok_bb);
                    let hi_off = self.b.binary(BinaryOp::Isub, u32_v, cd800);
                    let lo_off = self.b.binary(BinaryOp::Isub, u2_32, cdc00);
                    let s10 = self.b.iconst(Type::I32, 10);
                    let c10000 = self.b.iconst(Type::I32, 0x10000);
                    let hi_sh = self.b.binary(BinaryOp::Ishl, hi_off, s10);
                    let comb0 = self.b.binary(BinaryOp::Bor, hi_sh, lo_off);
                    let comb = self.b.binary(BinaryOp::Iadd, comb0, c10000);
                    self.b.def_var(ch_var, comb);
                    self.b.jump(ok_ch_bb, &[]);

                    self.b.switch_to_block(pair_bad_bb);
                    let bsome = self.construct(opt_u16_ty, some_v, &[V::Scalar(u2)])?;
                    self.store(buf_place, bsome, opt_u16_ty)?;
                    self.b.jump(err_bb, &[]);

                    self.b.switch_to_block(ok_ch_bb);
                    let final_ch = self.b.use_var(ch_var);
                    let ok_res = self.construct(res_ty, ok_v, &[V::Scalar(final_ch)])?;
                    let sv = self.construct(ret_ty, some_v, &[ok_res])?;
                    if let Some(d) = dest {
                        self.store(d, sv, ret_ty)?;
                    }
                    self.b.jump(join, &[]);

                    self.b.switch_to_block(err_bb);
                    let eu = self.b.use_var(err_u_var);
                    let eslot = self.slot(2, 2)?;
                    self.b.store(MemFlags::aligned(2), eu, eslot, 0);
                    let eval = self.canonical_owned(eslot, err_ty)?;
                    let err_res = self.construct(res_ty, err_v, &[eval])?;
                    let sev = self.construct(ret_ty, some_v, &[err_res])?;
                    if let Some(d) = dest {
                        self.store(d, sev, ret_ty)?;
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
        if self.incoming_stream(iter_ty).is_some()
            && let Some((lis_off, _)) = self.field_offset_by_name(iter_ty, "listener")?
            && let Some(res_def) = self.world.prelude_def("Result", true)
            && let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok")
            && let Some(err_v) = self.adt_variant_by_name(res_def, "Err")
            && self.world.tys.args_of(ret_ty).len() == 1
        {
            let res_ty = self.world.tys.arg(ret_ty, 0);
            let ts_ty = self.world.tys.arg(res_ty, 0);
            let lis_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, lis_off as i32);
            let fd = self.b.load(Type::I32, MemFlags::aligned(4), lis_ptr, 0);
            let accept_fn = self.ctx.get_or_declare_func(
                self.module,
                "accept",
                Signature::new(&[Type::I32, Type::Ptr, Type::Ptr], &[Type::I32]),
                Linkage::Import,
                Visibility::Default,
            );
            let errno_fn = self.ctx.get_or_declare_func(
                self.module,
                "__errno_location",
                Signature::new(&[], &[Type::Ptr]),
                Linkage::Import,
                Visibility::Default,
            );
            let null_p = self.b.iconst(Type::Ptr, 0);
            let cfd = self.b.call(accept_fn, &[fd, null_p, null_p], &[Type::I32])[0];
            let zero32 = self.b.iconst(Type::I32, 0);
            let is_ok = self.b.icmp(IntCC::Sge, cfd, zero32);
            let dest = self.dest(ret_ty)?;
            let ok_bb = self.b.create_block();
            let err_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(is_ok, ok_bb, &[], err_bb, &[]);
            self.b.switch_to_block(ok_bb);
            let tslot = self.slot(4, 4)?;
            self.b.store(MemFlags::aligned(4), cfd, tslot, 0);
            let tval = self.canonical_owned(tslot, ts_ty)?;
            let okr = self.construct(res_ty, ok_v, &[tval])?;
            let sv = self.construct(ret_ty, some_v, &[okr])?;
            if let Some(d) = dest {
                self.store(d, sv, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(err_bb);
            let ep = self.b.call(errno_fn, &[], &[Type::Ptr])[0];
            let ec = self.b.load(Type::I32, MemFlags::aligned(4), ep, 0);
            let ec64 = self.b.cast(CastOp::Zext, Type::I64, ec);
            let sh32 = self.b.iconst(Type::I64, 32);
            let tag2 = self.b.iconst(Type::I64, 2);
            let sh_ec = self.b.binary(BinaryOp::Ishl, ec64, sh32);
            let tagged = self.b.binary(BinaryOp::Bor, sh_ec, tag2);
            let io_e = V::Scalar(self.b.cast(CastOp::Bitcast, Type::Ptr, tagged));
            let errr = self.construct(res_ty, err_v, &[io_e])?;
            let sev = self.construct(ret_ty, some_v, &[errr])?;
            if let Some(d) = dest {
                self.store(d, sev, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }
        if let Some((i1_off, i1_ty, i2_off, i2_ty, _)) = self.vec_deque_iter_offsets(iter_ty)? {
            let dest = self.dest(ret_ty)?;
            let i1_addr = self.ptr_add(iter_addr, i1_off);
            let Some(v1) = self.emit_iter_next(i1_addr, i1_ty, ret_ty, expr)? else {
                return Ok(None);
            };
            let p1 = self.spill(v1, ret_ty)?;
            let is_some = self.variant_test(p1, ret_ty, some_v)?.unwrap_or_else(|| self.b.iconst(Type::I8, 0));
            let hit1_bb = self.b.create_block();
            let try2_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(is_some, hit1_bb, &[], try2_bb, &[]);
            self.b.switch_to_block(hit1_bb);
            if let Some(d) = dest {
                let rv = self.read(p1, ret_ty)?;
                self.store(d, rv, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(try2_bb);
            let i2_addr = self.ptr_add(iter_addr, i2_off);
            let Some(v2) = self.emit_iter_next(i2_addr, i2_ty, ret_ty, expr)? else {
                return Ok(None);
            };
            if let Some(d) = dest {
                self.store(d, v2, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }
        if self.world.tys.kind(iter_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(iter_ty)) == "std::path::Ancestors"
            && let Some((next_off, opt_ty)) = self.field_offset_by_name(iter_ty, "next")?
            && opt_ty == ret_ty
            && let Some(path_adt) = self.world.path_def("std::path::Path")
        {
            let path_adt_ty = self.world.tys.adt(path_adt, &[]);
            if let Some((parent_def, _)) = self.world.ext_methods(path_adt_ty, "parent", true).first().copied() {
                let opt_ptr = self.ptr_add(iter_addr, next_off);
                let opt_place = Place::Mem(opt_ptr, None);
                let cur = self.read(opt_place, ret_ty)?;
                let cur_p = self.spill(cur, ret_ty)?;
                let path_ref_ty = self.world.tys.arg(ret_ty, 0);
                let some_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                if let Some(cond) = self.variant_test(cur_p, ret_ty, some_v)? {
                    self.b.brif(cond, some_bb, &[], done_bb, &[]);
                } else {
                    self.b.jump(some_bb, &[]);
                }
                self.b.switch_to_block(some_bb);
                let fp = self.project_field_any(cur_p, ret_ty, some_v, 0, expr)?;
                let pv = self.read(fp, path_ref_ty)?;
                let next_opt = if let Some(v) = self.try_lower_std_method(parent_def, &[(pv, path_ref_ty)], ret_ty, expr)? {
                    v
                } else if self.world.ext_mono(parent_def, Tys::UNIT).is_some() {
                    let pabi = self.abi_for(parent_def, Tys::UNIT, expr)?;
                    self.call_args(&pabi, &[(pv, path_ref_ty)], ret_ty)?
                } else {
                    self.construct(ret_ty, none_v, &[])?
                };
                if !self.dead() {
                    self.store(opt_place, next_opt, ret_ty)?;
                    self.b.jump(done_bb, &[]);
                }
                self.b.switch_to_block(done_bb);
                return self.read(cur_p, ret_ty).map(Some);
            }
        }
        if self.world.tys.kind(iter_ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(iter_ty)).as_str(),
                "alloc::io::util::Lines" | "alloc::io::util::Split"
            )
            && let Some((buf_off, buf_ty)) = self.field_offset_by_name(iter_ty, "buf")?
            && let Some(res_def) = self.world.prelude_def("Result", true)
            && let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok")
            && let Some(err_v) = self.adt_variant_by_name(res_def, "Err")
            && self.world.tys.args_of(ret_ty).len() == 1
        {
            let res_ty = self.world.tys.arg(ret_ty, 0);
            if self.world.tys.kind(res_ty) == K::Adt && self.world.tys.a(res_ty) == res_def && self.world.tys.args_of(res_ty).len() == 2 {
                let item_buf_ty = self.world.tys.arg(res_ty, 0);
                let err_ty = self.world.tys.arg(res_ty, 1);
                let is_lines = self.world.path_small(self.world.tys.a(iter_ty)) == "alloc::io::util::Lines";
                let delim_val = if is_lines {
                    Some(self.b.iconst(Type::I8, b'\n' as u128))
                } else if let Some((delim_off, _)) = self.field_offset_by_name(iter_ty, "delim")? {
                    Some(self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, delim_off as i32))
                } else {
                    None
                };
                let buf_ref_ty = self.world.tys.reference(buf_ty, true);
                if let Some(delim_b) = delim_val
                    && self.can_emit_io_read_chunk(buf_ref_ty)?
                    && let Some((ptr_off, cap_off, len_off, _)) = self.vec_field_offsets(item_buf_ty)?
                {
                    let ib_lay = self.lay(item_buf_ty)?;
                    let ib_slot = self.slot(ib_lay.size.max(1), ib_lay.align.max(1))?;
                    let align1 = self.b.iconst(Type::Ptr, 1);
                    let zero64 = self.b.iconst(Type::I64, 0);
                    self.b.store(MemFlags::aligned(8), align1, ib_slot, ptr_off as i32);
                    self.b.store(MemFlags::aligned(8), zero64, ib_slot, cap_off as i32);
                    self.b.store(MemFlags::aligned(8), zero64, ib_slot, len_off as i32);
                    let ib_ref_ty = self.world.tys.reference(item_buf_ty, true);
                    let read_res_ty = self.world.tys.adt(res_def, &[Tys::USIZE, err_ty]);
                    let bp = self.ptr_add(iter_addr, buf_off);
                    if let Some(rv) = self.emit_io_read_until(
                        (V::Scalar(bp), buf_ref_ty),
                        delim_b,
                        (V::Scalar(ib_slot), ib_ref_ty),
                        read_res_ty,
                        expr,
                    )? {
                        let dest = self.dest(ret_ty)?;
                        let rp = self.spill(rv, read_res_ty)?;
                        let is_ok = self
                            .variant_test(rp, read_res_ty, ok_v)?
                            .unwrap_or_else(|| self.b.iconst(Type::I8, 0));
                        let ok_bb = self.b.create_block();
                        let eof_bb = self.b.create_block();
                        let non_empty_bb = self.b.create_block();
                        let err_bb = self.b.create_block();
                        let join = self.b.create_block();
                        self.b.brif(is_ok, ok_bb, &[], err_bb, &[]);

                        self.b.switch_to_block(ok_bb);
                        let np = self.project_field_any(rp, read_res_ty, ok_v, 0, expr)?;
                        let nv = self.read(np, Tys::USIZE)?;
                        let n = self.scalar(nv, Tys::USIZE)?;
                        let is_eof = self.b.icmp(IntCC::Eq, n, zero64);
                        self.b.brif(is_eof, eof_bb, &[], non_empty_bb, &[]);

                        self.b.switch_to_block(eof_bb);
                        self.drop_glue(ib_slot, item_buf_ty, None)?;
                        let none_val = self.construct(ret_ty, none_v, &[])?;
                        if let Some(d) = dest {
                            self.store(d, none_val, ret_ty)?;
                        }
                        self.b.jump(join, &[]);

                        self.b.switch_to_block(non_empty_bb);
                        let one64 = self.b.iconst(Type::I64, 1);
                        let vptr = self.b.load(Type::Ptr, MemFlags::aligned(8), ib_slot, ptr_off as i32);
                        let vlen = self.b.load(Type::I64, MemFlags::aligned(8), ib_slot, len_off as i32);
                        let has_b = self.b.icmp(IntCC::Ugt, vlen, zero64);
                        let chk_last = self.b.create_block();
                        let strip_d = self.b.create_block();
                        let after_strip = self.b.create_block();
                        self.b.brif(has_b, chk_last, &[], after_strip, &[]);
                        self.b.switch_to_block(chk_last);
                        let last_i = self.b.binary(BinaryOp::Isub, vlen, one64);
                        let last_p = self.b.cast(CastOp::Bitcast, Type::Ptr, last_i);
                        let last_a = self.b.binary(BinaryOp::Iadd, vptr, last_p);
                        let last_b = self.b.load(Type::I8, MemFlags::aligned(1), last_a, 0);
                        let is_delim = self.b.icmp(IntCC::Eq, last_b, delim_b);
                        self.b.brif(is_delim, strip_d, &[], after_strip, &[]);
                        self.b.switch_to_block(strip_d);
                        self.b.store(MemFlags::aligned(8), last_i, ib_slot, len_off as i32);
                        if is_lines {
                            let has_cr = self.b.icmp(IntCC::Ugt, last_i, zero64);
                            let chk_cr = self.b.create_block();
                            let strip_cr = self.b.create_block();
                            self.b.brif(has_cr, chk_cr, &[], after_strip, &[]);
                            self.b.switch_to_block(chk_cr);
                            let cr_i = self.b.binary(BinaryOp::Isub, last_i, one64);
                            let cr_p = self.b.cast(CastOp::Bitcast, Type::Ptr, cr_i);
                            let cr_a = self.b.binary(BinaryOp::Iadd, vptr, cr_p);
                            let cr_b = self.b.load(Type::I8, MemFlags::aligned(1), cr_a, 0);
                            let cr8 = self.b.iconst(Type::I8, b'\r' as u128);
                            let is_cr = self.b.icmp(IntCC::Eq, cr_b, cr8);
                            self.b.brif(is_cr, strip_cr, &[], after_strip, &[]);
                            self.b.switch_to_block(strip_cr);
                            self.b.store(MemFlags::aligned(8), cr_i, ib_slot, len_off as i32);
                            self.b.jump(after_strip, &[]);
                        } else {
                            self.b.jump(after_strip, &[]);
                        }
                        self.b.switch_to_block(after_strip);
                        let ib_val = self.read(Place::Mem(ib_slot, None), item_buf_ty)?;
                        let ok_res = self.construct(res_ty, ok_v, &[ib_val])?;
                        let some_ok = self.construct(ret_ty, some_v, &[ok_res])?;
                        if let Some(d) = dest {
                            self.store(d, some_ok, ret_ty)?;
                        }
                        self.b.jump(join, &[]);

                        self.b.switch_to_block(err_bb);
                        self.drop_glue(ib_slot, item_buf_ty, None)?;
                        let ep = self.project_field_any(rp, read_res_ty, err_v, 0, expr)?;
                        let ev = self.read(ep, err_ty)?;
                        let err_res = self.construct(res_ty, err_v, &[ev])?;
                        let some_err = self.construct(ret_ty, some_v, &[err_res])?;
                        if let Some(d) = dest {
                            self.store(d, some_err, ret_ty)?;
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
        if let Some(sp) = self.str_matches_char_iter_offsets(iter_ty)? {
            let dest = self.dest(ret_ty)?;
            let hs_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, sp.haystack_off as i32);
            let finger0 = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.finger_off as i32);
            let fback = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sp.finger_back_off as i32);
            let needle_ch = self.b.load(Type::I32, MemFlags::aligned(4), iter_addr, sp.needle_off as i32);
            let scan_hdr = self.b.create_block();
            let scan_body = self.b.create_block();
            let hit_bb = self.b.create_block();
            let miss_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            let f_var = self.b.declare_var(Type::I64);
            self.b.def_var(f_var, finger0);
            self.b.jump(scan_hdr, &[]);
            self.b.switch_to_block(scan_hdr);
            let cur_f = self.b.use_var(f_var);
            let more = self.b.icmp(IntCC::Ult, cur_f, fback);
            self.b.brif(more, scan_body, &[], none_bb, &[]);
            self.b.switch_to_block(scan_body);
            let fp = self.b.cast(CastOp::Bitcast, Type::Ptr, cur_f);
            let p0 = self.b.binary(BinaryOp::Iadd, hs_ptr, fp);
            let (ch, w) = self.emit_decode_utf8_char(p0);
            let next_f = self.b.binary(BinaryOp::Iadd, cur_f, w);
            let eq = self.b.icmp(IntCC::Eq, ch, needle_ch);
            self.b.brif(eq, hit_bb, &[], miss_bb, &[]);
            self.b.switch_to_block(miss_bb);
            self.b.def_var(f_var, next_f);
            self.b.jump(scan_hdr, &[]);
            self.b.switch_to_block(hit_bb);
            self.b.store(MemFlags::aligned(8), next_f, iter_addr, sp.finger_off as i32);
            let sv = self.construct(ret_ty, some_v, &[V::Pair(p0, w)])?;
            if let Some(d) = dest {
                self.store(d, sv, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(none_bb);
            self.b.store(MemFlags::aligned(8), fback, iter_addr, sp.finger_off as i32);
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
        if let Some(mi) = self.str_matches_iter_offsets(iter_ty)? {
            let dest = self.dest(ret_ty)?;
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let zero32 = self.b.iconst(Type::I32, 0);
            let memcmp = self.ctx.get_or_declare_func(
                self.module,
                "memcmp",
                Signature::new(&[Type::Ptr, Type::Ptr, Type::I64], &[Type::I32]),
                Linkage::Import,
                Visibility::Default,
            );
            let hs_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, mi.haystack_off as i32);
            let hs_len = self
                .b
                .load(Type::I64, MemFlags::aligned(8), iter_addr, (mi.haystack_off + 8) as i32);
            let nd_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, mi.needle_off as i32);
            let nd_len = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, (mi.needle_off + 8) as i32);
            let pos0 = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, mi.pos_off as i32);
            let empty_nd_bb = self.b.create_block();
            let empty_step_bb = self.b.create_block();
            let empty_emit_bb = self.b.create_block();
            let scan_hdr = self.b.create_block();
            let scan_body = self.b.create_block();
            let scan_step = self.b.create_block();
            let match_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            let f_var = self.b.declare_var(Type::I64);
            self.b.def_var(f_var, pos0);
            let nd_empty = self.b.icmp(IntCC::Eq, nd_len, zero64);
            self.b.brif(nd_empty, empty_nd_bb, &[], scan_hdr, &[]);

            self.b.switch_to_block(empty_nd_bb);
            let valid_empty = self.b.icmp(IntCC::Ule, pos0, hs_len);
            self.b.brif(valid_empty, empty_step_bb, &[], none_bb, &[]);

            self.b.switch_to_block(empty_step_bb);
            let next_empty_var = self.b.declare_var(Type::I64);
            let at_end = self.b.icmp(IntCC::Eq, pos0, hs_len);
            let plus1 = self.b.binary(BinaryOp::Iadd, hs_len, one64);
            self.b.def_var(next_empty_var, plus1);
            let adv_bb = self.b.create_block();
            self.b.brif(at_end, empty_emit_bb, &[], adv_bb, &[]);

            self.b.switch_to_block(adv_bb);
            let pp = self.b.cast(CastOp::Bitcast, Type::Ptr, pos0);
            let p0 = self.b.binary(BinaryOp::Iadd, hs_ptr, pp);
            let (_, w) = self.emit_decode_utf8_char(p0);
            let np = self.b.binary(BinaryOp::Iadd, pos0, w);
            self.b.def_var(next_empty_var, np);
            self.b.jump(empty_emit_bb, &[]);

            self.b.switch_to_block(empty_emit_bb);
            let ne = self.b.use_var(next_empty_var);
            self.b.store(MemFlags::aligned(8), ne, iter_addr, mi.pos_off as i32);
            let pp = self.b.cast(CastOp::Bitcast, Type::Ptr, pos0);
            let mp = self.b.binary(BinaryOp::Iadd, hs_ptr, pp);
            let sv = self.construct(ret_ty, some_v, &[V::Pair(mp, zero64)])?;
            if let Some(d) = dest {
                self.store(d, sv, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(scan_hdr);
            let cur_f = self.b.use_var(f_var);
            let end_of_pat = self.b.binary(BinaryOp::Iadd, cur_f, nd_len);
            let in_bounds = self.b.icmp(IntCC::Ule, end_of_pat, hs_len);
            self.b.brif(in_bounds, scan_body, &[], none_bb, &[]);

            self.b.switch_to_block(scan_body);
            let fp = self.b.cast(CastOp::Bitcast, Type::Ptr, cur_f);
            let at = self.b.binary(BinaryOp::Iadd, hs_ptr, fp);
            let c = self.b.call(memcmp, &[at, nd_ptr, nd_len], &[Type::I32])[0];
            let eq = self.b.icmp(IntCC::Eq, c, zero32);
            self.b.brif(eq, match_bb, &[], scan_step, &[]);

            self.b.switch_to_block(scan_step);
            let nf = self.b.binary(BinaryOp::Iadd, cur_f, one64);
            self.b.def_var(f_var, nf);
            self.b.jump(scan_hdr, &[]);

            self.b.switch_to_block(match_bb);
            let next_pos = self.b.binary(BinaryOp::Iadd, cur_f, nd_len);
            self.b.store(MemFlags::aligned(8), next_pos, iter_addr, mi.pos_off as i32);
            let fp = self.b.cast(CastOp::Bitcast, Type::Ptr, cur_f);
            let mp = self.b.binary(BinaryOp::Iadd, hs_ptr, fp);
            let sv = self.construct(ret_ty, some_v, &[V::Pair(mp, nd_len)])?;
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
                    let mapped = self.call_iter_fn(f_addr, m.f_ty, &[(item_v, inner_item_ty)], out_ty, expr)?;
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
        if let Some(r) = self.repeat_n_iter_offsets(iter_ty)? {
            let is_copy = self.is_bitwise_copy(r.elem_ty);
            let clone_method = if !is_copy {
                self.world.lang_def("clone").and_then(|t| self.world.trait_method(t, "clone"))
            } else {
                None
            };
            if is_copy || clone_method.is_some() {
                let opt_place = Place::Mem(self.ptr_add(iter_addr, r.inner_off), None);
                if let Some(is_some) = self.variant_test(opt_place, r.opt_ty, some_v)? {
                    let dest = self.dest(ret_ty)?;
                    let some_bb = self.b.create_block();
                    let last_bb = self.b.create_block();
                    let more_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join = self.b.create_block();
                    self.b.brif(is_some, some_bb, &[], none_bb, &[]);

                    self.b.switch_to_block(some_bb);
                    let inner_p = self.project_field_any(opt_place, r.opt_ty, some_v, 0, expr)?;
                    let inner_addr = self.place_addr(inner_p, r.inner_ty, expr)?;
                    let cnt = self.b.load(Type::I64, MemFlags::aligned(8), inner_addr, r.count_off as i32);
                    let one = self.b.iconst(Type::I64, 1);
                    let is_last = self.b.icmp(IntCC::Eq, cnt, one);
                    self.b.brif(is_last, last_bb, &[], more_bb, &[]);

                    self.b.switch_to_block(last_bb);
                    let elem_addr_l = self.ptr_add(inner_addr, r.elem_off);
                    let elem_l = self.read(Place::Mem(elem_addr_l, None), r.elem_ty)?;
                    let none_inner = self.construct(r.opt_ty, none_v, &[])?;
                    self.store(opt_place, none_inner, r.opt_ty)?;
                    let sval_l = self.construct(ret_ty, some_v, &[elem_l])?;
                    if let Some(d) = dest {
                        self.store(d, sval_l, ret_ty)?;
                    }
                    self.b.jump(join, &[]);

                    self.b.switch_to_block(more_bb);
                    let elem_addr_m = self.ptr_add(inner_addr, r.elem_off);
                    let elem_m = if is_copy {
                        self.read(Place::Mem(elem_addr_m, None), r.elem_ty)?
                    } else {
                        self.lower_clone_value(elem_addr_m, r.elem_ty, clone_method.expect("clone_def"), expr)?
                    };
                    if !self.dead() {
                        let next_cnt = self.b.binary(BinaryOp::Isub, cnt, one);
                        self.b.store(MemFlags::aligned(8), next_cnt, inner_addr, r.count_off as i32);
                        let sval_m = self.construct(ret_ty, some_v, &[elem_m])?;
                        if let Some(d) = dest {
                            self.store(d, sval_m, ret_ty)?;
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
        }
        if let Some(ck) = self.chunks_iter_offsets(iter_ty)? {
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, ck.v_off as i32);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, (ck.v_off + 8) as i32);
            let cs = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, ck.cs_off as i32);
            let zero = self.b.iconst(Type::I64, 0);
            let has = self.b.icmp(IntCC::Ne, len, zero);
            let elem_lay = self.lay(ck.elem_ty)?;
            let dest = self.dest(ret_ty)?;
            let some_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(has, some_bb, &[], none_bb, &[]);

            self.b.switch_to_block(some_bb);
            let lt = self.b.icmp(IntCC::Ult, len, cs);
            let take = self.b.select(lt, len, cs);
            let rem_len = self.b.binary(BinaryOp::Isub, len, take);
            let sval = if ck.is_rev {
                self.b.store(MemFlags::aligned(8), rem_len, iter_addr, (ck.v_off + 8) as i32);
                let chunk_ptr = if elem_lay.size == 0 {
                    ptr
                } else {
                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                    let off = self.b.binary(BinaryOp::Imul, rem_len, es);
                    let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                    self.b.binary(BinaryOp::Iadd, ptr, off_p)
                };
                self.construct(ret_ty, some_v, &[V::Pair(chunk_ptr, take)])?
            } else {
                let rem_ptr = if elem_lay.size == 0 {
                    ptr
                } else {
                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                    let off = self.b.binary(BinaryOp::Imul, take, es);
                    let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                    self.b.binary(BinaryOp::Iadd, ptr, off_p)
                };
                self.b.store(MemFlags::aligned(8), rem_ptr, iter_addr, ck.v_off as i32);
                self.b.store(MemFlags::aligned(8), rem_len, iter_addr, (ck.v_off + 8) as i32);
                self.construct(ret_ty, some_v, &[V::Pair(ptr, take)])?
            };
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
        if let Some(pk) = self.peekable_iter_offsets(iter_ty)?
            && self.iter_item_ty(pk.iter_ty)?.is_some()
        {
            let peeked_p = Place::Mem(self.ptr_add(iter_addr, pk.peeked_off), None);
            if let Some(has_peeked) = self.variant_test(peeked_p, pk.peeked_ty, some_v)? {
                let dest = self.dest(ret_ty)?;
                let peeked_bb = self.b.create_block();
                let inner_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(has_peeked, peeked_bb, &[], inner_bb, &[]);

                self.b.switch_to_block(peeked_bb);
                let inner_opt_p = self.project_field_any(peeked_p, pk.peeked_ty, some_v, 0, expr)?;
                let inner_val = self.read(inner_opt_p, ret_ty)?;
                let outer_none = self.construct(pk.peeked_ty, none_v, &[])?;
                self.store(peeked_p, outer_none, pk.peeked_ty)?;
                if let Some(d) = dest {
                    self.store(d, inner_val, ret_ty)?;
                }
                self.b.jump(join, &[]);

                self.b.switch_to_block(inner_bb);
                let inner_addr = self.ptr_add(iter_addr, pk.iter_off);
                let Some(next_val) = self.emit_iter_next(inner_addr, pk.iter_ty, ret_ty, expr)? else {
                    return Ok(None);
                };
                if !self.dead() {
                    if let Some(d) = dest {
                        self.store(d, next_val, ret_ty)?;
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
        if let Some(ws) = self.str_split_whitespace_iter_offsets(iter_ty)? {
            let dest = self.dest(ret_ty)?;
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            let finished = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, ws.finished_off as i32);
            let start = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, ws.start_off as i32);
            let end = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, ws.end_off as i32);
            let hs_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, ws.haystack_off as i32);
            let is_fin = self.b.icmp(IntCC::Ne, finished, zero8);
            let at_end0 = self.b.icmp(IntCC::Uge, start, end);
            let early_none = self.b.binary(BinaryOp::Bor, is_fin, at_end0);
            let pos_var = self.b.declare_var(Type::I64);
            self.b.def_var(pos_var, start);
            let word_start_var = self.b.declare_var(Type::I64);
            self.b.def_var(word_start_var, start);
            let skip_hdr = self.b.create_block();
            let skip_body = self.b.create_block();
            let skip_adv = self.b.create_block();
            let word_init = self.b.create_block();
            let word_hdr = self.b.create_block();
            let word_body = self.b.create_block();
            let word_adv = self.b.create_block();
            let emit_ws_bb = self.b.create_block();
            let emit_eof_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(early_none, none_bb, &[], skip_hdr, &[]);

            self.b.switch_to_block(skip_hdr);
            let p_skip = self.b.use_var(pos_var);
            let more_skip = self.b.icmp(IntCC::Ult, p_skip, end);
            self.b.brif(more_skip, skip_body, &[], none_bb, &[]);

            self.b.switch_to_block(skip_body);
            let (is_ws1, clen1) = self.emit_decode_utf8_ws(hs_ptr, p_skip);
            let clen1_var = self.b.declare_var(Type::I64);
            self.b.def_var(clen1_var, clen1);
            self.b.brif(is_ws1, skip_adv, &[], word_init, &[]);

            self.b.switch_to_block(skip_adv);
            let c1_a = self.b.use_var(clen1_var);
            let next_p1 = self.b.binary(BinaryOp::Iadd, p_skip, c1_a);
            self.b.def_var(pos_var, next_p1);
            self.b.jump(skip_hdr, &[]);

            self.b.switch_to_block(word_init);
            self.b.def_var(word_start_var, p_skip);
            let c1_b = self.b.use_var(clen1_var);
            let after_first = self.b.binary(BinaryOp::Iadd, p_skip, c1_b);
            self.b.def_var(pos_var, after_first);
            self.b.jump(word_hdr, &[]);

            self.b.switch_to_block(word_hdr);
            let p_word = self.b.use_var(pos_var);
            let more_word = self.b.icmp(IntCC::Ult, p_word, end);
            self.b.brif(more_word, word_body, &[], emit_eof_bb, &[]);

            self.b.switch_to_block(word_body);
            let (is_ws2, clen2) = self.emit_decode_utf8_ws(hs_ptr, p_word);
            let clen2_var = self.b.declare_var(Type::I64);
            self.b.def_var(clen2_var, clen2);
            self.b.brif(is_ws2, emit_ws_bb, &[], word_adv, &[]);

            self.b.switch_to_block(word_adv);
            let c2_a = self.b.use_var(clen2_var);
            let next_p2 = self.b.binary(BinaryOp::Iadd, p_word, c2_a);
            self.b.def_var(pos_var, next_p2);
            self.b.jump(word_hdr, &[]);

            self.b.switch_to_block(emit_ws_bb);
            let w_start1 = self.b.use_var(word_start_var);
            let w_end1 = self.b.use_var(pos_var);
            let c2_b = self.b.use_var(clen2_var);
            let next_st1 = self.b.binary(BinaryOp::Iadd, w_end1, c2_b);
            self.b.store(MemFlags::aligned(8), next_st1, iter_addr, ws.start_off as i32);
            self.b.store(MemFlags::aligned(8), next_st1, iter_addr, ws.front_off as i32);
            let next_st1_p = self.b.cast(CastOp::Bitcast, Type::Ptr, next_st1);
            let next_ch1 = self.b.binary(BinaryOp::Iadd, hs_ptr, next_st1_p);
            self.b.store(MemFlags::aligned(8), next_ch1, iter_addr, ws.chars_ptr_off as i32);
            let w_start1_p = self.b.cast(CastOp::Bitcast, Type::Ptr, w_start1);
            let sl_ptr1 = self.b.binary(BinaryOp::Iadd, hs_ptr, w_start1_p);
            let sl_len1 = self.b.binary(BinaryOp::Isub, w_end1, w_start1);
            let sval1 = self.construct(ret_ty, some_v, &[V::Pair(sl_ptr1, sl_len1)])?;
            if let Some(d) = dest {
                self.store(d, sval1, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(emit_eof_bb);
            let w_start2 = self.b.use_var(word_start_var);
            self.b.store(MemFlags::aligned(8), end, iter_addr, ws.start_off as i32);
            self.b.store(MemFlags::aligned(8), end, iter_addr, ws.front_off as i32);
            self.b.store(MemFlags::aligned(1), one8, iter_addr, ws.finished_off as i32);
            let end_p2 = self.b.cast(CastOp::Bitcast, Type::Ptr, end);
            let next_ch2 = self.b.binary(BinaryOp::Iadd, hs_ptr, end_p2);
            self.b.store(MemFlags::aligned(8), next_ch2, iter_addr, ws.chars_ptr_off as i32);
            let w_start2_p = self.b.cast(CastOp::Bitcast, Type::Ptr, w_start2);
            let sl_ptr2 = self.b.binary(BinaryOp::Iadd, hs_ptr, w_start2_p);
            let sl_len2 = self.b.binary(BinaryOp::Isub, end, w_start2);
            let sval2 = self.construct(ret_ty, some_v, &[V::Pair(sl_ptr2, sl_len2)])?;
            if let Some(d) = dest {
                self.store(d, sval2, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(none_bb);
            self.b.store(MemFlags::aligned(8), end, iter_addr, ws.start_off as i32);
            self.b.store(MemFlags::aligned(8), end, iter_addr, ws.front_off as i32);
            self.b.store(MemFlags::aligned(1), one8, iter_addr, ws.finished_off as i32);
            let end_pn = self.b.cast(CastOp::Bitcast, Type::Ptr, end);
            let next_chn = self.b.binary(BinaryOp::Iadd, hs_ptr, end_pn);
            self.b.store(MemFlags::aligned(8), next_chn, iter_addr, ws.chars_ptr_off as i32);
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
        if let Some((impl_fn, rargs, _)) = self.concrete_iter_method(iter_ty, "core::iter::traits::iterator::Iterator", "next") {
            let ref_mut_ty = self.world.tys.reference(iter_ty, true);
            let abi = self.abi_for(impl_fn, rargs, expr)?;
            return self.call_args(&abi, &[(V::Scalar(iter_addr), ref_mut_ty)], ret_ty).map(Some);
        }
        Ok(None)
    }

    pub(super) fn try_drop_iter_adt(&mut self, addr: Value, ty: Ty, _def: u32, state: &mut DropState) -> R<bool> {
        if let Some(c) = self.cloned_iter_offsets(ty)? {
            if self.needs_drop(c.it_ty)? {
                let ip = self.ptr_add(addr, c.it_off);
                state.depth += 1;
                self.drop_glue_depth(ip, c.it_ty, state)?;
                state.depth -= 1;
            }
            return Ok(true);
        }
        if self.world.tys.kind(ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ty)) == "alloc::string::Drain"
            && let Some((str_off, str_ptr_ty)) = self.adt_field_by_name(ty, "string")?
            && let Some((start_off, _)) = self.adt_field_by_name(ty, "start")?
            && let Some((end_off, _)) = self.adt_field_by_name(ty, "end")?
            && self.world.tys.kind(str_ptr_ty).is_ptr()
            && let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(self.world.tys.inner(str_ptr_ty))?
        {
            let str_addr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, str_off as i32);
            let start = self.b.load(Type::I64, MemFlags::aligned(8), addr, start_off as i32);
            let end = self.b.load(Type::I64, MemFlags::aligned(8), addr, end_off as i32);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), str_addr, len_off as i32);
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), str_addr, ptr_off as i32);
            let tail_len = self.b.binary(BinaryOp::Isub, len, end);
            let zero = self.b.iconst(Type::I64, 0);
            let has_tail = self.b.icmp(IntCC::Ne, tail_len, zero);
            let mv_bb = self.b.create_block();
            let done_bb = self.b.create_block();
            self.b.brif(has_tail, mv_bb, &[], done_bb, &[]);
            self.b.switch_to_block(mv_bb);
            let start_p = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
            let end_p = self.b.cast(CastOp::Bitcast, Type::Ptr, end);
            let dst = self.b.binary(BinaryOp::Iadd, ptr, start_p);
            let src = self.b.binary(BinaryOp::Iadd, ptr, end_p);
            self.b.memmove(dst, src, tail_len);
            self.b.jump(done_bb, &[]);
            self.b.switch_to_block(done_bb);
            let removed = self.b.binary(BinaryOp::Isub, end, start);
            let new_len = self.b.binary(BinaryOp::Isub, len, removed);
            self.b.store(MemFlags::aligned(8), new_len, str_addr, len_off as i32);
            return Ok(true);
        }
        if let Some(d) = self.extract_offsets(ty)? {
            self.finish_extract(addr, d, state)?;
            return Ok(true);
        }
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
        if let Some(sp) = self.splice_iter_offsets(ty)? {
            let d = &sp.drain;
            let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(d.vec_ty)? else {
                return Ok(false);
            };
            let Some((s_ptr_off, s_end_off, _, _)) = self.slice_iter_offsets(d.iter_ty)? else {
                return Ok(false);
            };
            if self.iter_item_ty(sp.replace_ty)? != Some(elem_ty) {
                return Ok(false);
            }
            let Some(opt_def) = self.world.prelude_def("Option", true) else {
                return Ok(false);
            };
            let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
                return Ok(false);
            };
            let opt_elem_ty = self.world.tys.adt(opt_def, &[elem_ty]);
            let elem_lay = self.lay(elem_ty)?;
            if elem_lay.size > 0
                && (self.alloc_import("__rust_alloc").is_none()
                    || self.alloc_import("__rust_realloc").is_none()
                    || self.alloc_import("__rust_dealloc").is_none())
            {
                return Ok(false);
            }
            let drain_addr = self.ptr_add(addr, sp.drain_off);
            let replace_addr = self.ptr_add(addr, sp.replace_off);
            if self.needs_drop(elem_ty)? {
                let iter_addr = self.ptr_add(drain_addr, d.iter_off);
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

            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let vec_addr = self.b.load(Type::Ptr, MemFlags::aligned(8), drain_addr, d.vec_off as i32);
            let tail_start = self.b.load(Type::I64, MemFlags::aligned(8), drain_addr, d.tail_start_off as i32);
            let tail_len = self.b.load(Type::I64, MemFlags::aligned(8), drain_addr, d.tail_len_off as i32);
            let no_tail = self.b.icmp(IntCC::Eq, tail_len, zero64);

            let ext_hdr = self.b.create_block();
            let ext_body = self.b.create_block();
            let fill_hdr = self.b.create_block();
            let fill_next = self.b.create_block();
            let fill_store = self.b.create_block();
            let shift_left = self.b.create_block();
            let extra_init = self.b.create_block();
            let extra_hdr = self.b.create_block();
            let extra_body = self.b.create_block();
            let extra_finish = self.b.create_block();
            let extra_apply = self.b.create_block();
            let extra_none = self.b.create_block();
            let drop_rep = self.b.create_block();
            self.b.brif(no_tail, ext_hdr, &[], fill_hdr, &[]);

            self.b.switch_to_block(ext_hdr);
            let Some(enext) = self.emit_iter_next(replace_addr, sp.replace_ty, opt_elem_ty, NONE)? else {
                return Ok(false);
            };
            let ep = self.spill(enext, opt_elem_ty)?;
            let Some(e_is_some) = self.variant_test(ep, opt_elem_ty, some_v)? else {
                return Ok(false);
            };
            self.b.brif(e_is_some, ext_body, &[], drop_rep, &[]);

            self.b.switch_to_block(ext_body);
            let e_item_p = self.project_field_any(ep, opt_elem_ty, some_v, 0, NONE)?;
            let e_item_v = self.read(e_item_p, elem_ty)?;
            if !self.emit_vec_grow(vec_addr, ptr_off, cap_off, len_off, elem_ty, one64)? {
                return Ok(false);
            }
            let elen = self.b.load(Type::I64, MemFlags::aligned(8), vec_addr, len_off as i32);
            if elem_lay.size > 0 {
                let vptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vec_addr, ptr_off as i32);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let off = self.b.binary(BinaryOp::Imul, elen, es);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                let dst = self.b.binary(BinaryOp::Iadd, vptr, off_p);
                self.store(Place::Mem(dst, None), e_item_v, elem_ty)?;
            }
            let nel = self.b.binary(BinaryOp::Iadd, elen, one64);
            self.b.store(MemFlags::aligned(8), nel, vec_addr, len_off as i32);
            self.b.jump(ext_hdr, &[]);

            self.b.switch_to_block(fill_hdr);
            let cur_len = self.b.load(Type::I64, MemFlags::aligned(8), vec_addr, len_off as i32);
            let has_hole = self.b.icmp(IntCC::Ult, cur_len, tail_start);
            self.b.brif(has_hole, fill_next, &[], extra_init, &[]);

            self.b.switch_to_block(fill_next);
            let Some(fnext) = self.emit_iter_next(replace_addr, sp.replace_ty, opt_elem_ty, NONE)? else {
                return Ok(false);
            };
            let fp = self.spill(fnext, opt_elem_ty)?;
            let Some(f_is_some) = self.variant_test(fp, opt_elem_ty, some_v)? else {
                return Ok(false);
            };
            self.b.brif(f_is_some, fill_store, &[], shift_left, &[]);

            self.b.switch_to_block(fill_store);
            let f_item_p = self.project_field_any(fp, opt_elem_ty, some_v, 0, NONE)?;
            let f_item_v = self.read(f_item_p, elem_ty)?;
            if elem_lay.size > 0 {
                let vptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vec_addr, ptr_off as i32);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let off = self.b.binary(BinaryOp::Imul, cur_len, es);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                let dst = self.b.binary(BinaryOp::Iadd, vptr, off_p);
                self.store(Place::Mem(dst, None), f_item_v, elem_ty)?;
            }
            let ncl = self.b.binary(BinaryOp::Iadd, cur_len, one64);
            self.b.store(MemFlags::aligned(8), ncl, vec_addr, len_off as i32);
            self.b.jump(fill_hdr, &[]);

            self.b.switch_to_block(shift_left);
            let sl_start = self.b.load(Type::I64, MemFlags::aligned(8), vec_addr, len_off as i32);
            if elem_lay.size > 0 {
                let diff_pos = self.b.icmp(IntCC::Ne, sl_start, tail_start);
                let mv_bb = self.b.create_block();
                let sl_done = self.b.create_block();
                self.b.brif(diff_pos, mv_bb, &[], sl_done, &[]);
                self.b.switch_to_block(mv_bb);
                let vptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vec_addr, ptr_off as i32);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let doff = self.b.binary(BinaryOp::Imul, sl_start, es);
                let dp = self.b.cast(CastOp::Bitcast, Type::Ptr, doff);
                let dptr = self.b.binary(BinaryOp::Iadd, vptr, dp);
                let soff = self.b.binary(BinaryOp::Imul, tail_start, es);
                let sp_off = self.b.cast(CastOp::Bitcast, Type::Ptr, soff);
                let sptr = self.b.binary(BinaryOp::Iadd, vptr, sp_off);
                let bytes = self.b.binary(BinaryOp::Imul, tail_len, es);
                let memmove = self.ctx.get_or_declare_func(
                    self.module,
                    "memmove",
                    Signature::new(&[Type::Ptr, Type::Ptr, Type::I64], &[Type::Ptr]),
                    Linkage::Import,
                    Visibility::Default,
                );
                self.b.call(memmove, &[dptr, sptr, bytes], &[Type::Ptr]);
                self.b.jump(sl_done, &[]);
                self.b.switch_to_block(sl_done);
            }
            let sl_new_len = self.b.binary(BinaryOp::Iadd, sl_start, tail_len);
            self.b.store(MemFlags::aligned(8), sl_new_len, vec_addr, len_off as i32);
            self.b.jump(drop_rep, &[]);

            self.b.switch_to_block(extra_init);
            let tmp_ptr_var = self.b.declare_var(Type::Ptr);
            let tmp_cap_var = self.b.declare_var(Type::I64);
            let tmp_len_var = self.b.declare_var(Type::I64);
            let init_align = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
            self.b.def_var(tmp_ptr_var, init_align);
            self.b.def_var(tmp_cap_var, zero64);
            self.b.def_var(tmp_len_var, zero64);
            self.b.jump(extra_hdr, &[]);

            self.b.switch_to_block(extra_hdr);
            let Some(xnext) = self.emit_iter_next(replace_addr, sp.replace_ty, opt_elem_ty, NONE)? else {
                return Ok(false);
            };
            let xp = self.spill(xnext, opt_elem_ty)?;
            let Some(x_is_some) = self.variant_test(xp, opt_elem_ty, some_v)? else {
                return Ok(false);
            };
            self.b.brif(x_is_some, extra_body, &[], extra_finish, &[]);

            self.b.switch_to_block(extra_body);
            let x_item_p = self.project_field_any(xp, opt_elem_ty, some_v, 0, NONE)?;
            let x_item_v = self.read(x_item_p, elem_ty)?;
            let tlen = self.b.use_var(tmp_len_var);
            if elem_lay.size > 0 {
                let tcap = self.b.use_var(tmp_cap_var);
                let need_grow = self.b.icmp(IntCC::Eq, tlen, tcap);
                let grow_bb = self.b.create_block();
                let alloc_bb = self.b.create_block();
                let realloc_bb = self.b.create_block();
                let store_tmp = self.b.create_block();
                self.b.brif(need_grow, grow_bb, &[], store_tmp, &[]);

                self.b.switch_to_block(grow_bb);
                let four = self.b.iconst(Type::I64, 4);
                let doubled = self.b.binary(BinaryOp::Iadd, tcap, tcap);
                let is_z = self.b.icmp(IntCC::Eq, tcap, zero64);
                let ncap = self.b.select(is_z, four, doubled);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let nbytes = self.b.binary(BinaryOp::Imul, ncap, es);
                let align_v = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
                self.b.brif(is_z, alloc_bb, &[], realloc_bb, &[]);

                self.b.switch_to_block(alloc_bb);
                let Some(alloc_fn) = self.alloc_import("__rust_alloc") else {
                    return Ok(false);
                };
                let ares = self.b.call(alloc_fn, &[nbytes, align_v], &[Type::Ptr])[0];
                self.b.def_var(tmp_ptr_var, ares);
                self.b.def_var(tmp_cap_var, ncap);
                self.b.jump(store_tmp, &[]);

                self.b.switch_to_block(realloc_bb);
                let old_p = self.b.use_var(tmp_ptr_var);
                let old_bytes = self.b.binary(BinaryOp::Imul, tcap, es);
                let Some(realloc_fn) = self.alloc_import("__rust_realloc") else {
                    return Ok(false);
                };
                let rres = self.b.call(realloc_fn, &[old_p, old_bytes, align_v, nbytes], &[Type::Ptr])[0];
                self.b.def_var(tmp_ptr_var, rres);
                self.b.def_var(tmp_cap_var, ncap);
                self.b.jump(store_tmp, &[]);

                self.b.switch_to_block(store_tmp);
                let tp = self.b.use_var(tmp_ptr_var);
                let es2 = self.b.iconst(Type::I64, elem_lay.size as u128);
                let toff = self.b.binary(BinaryOp::Imul, tlen, es2);
                let toff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, toff);
                let tdst = self.b.binary(BinaryOp::Iadd, tp, toff_p);
                self.store(Place::Mem(tdst, None), x_item_v, elem_ty)?;
            }
            let ntlen = self.b.binary(BinaryOp::Iadd, tlen, one64);
            self.b.def_var(tmp_len_var, ntlen);
            self.b.jump(extra_hdr, &[]);

            self.b.switch_to_block(extra_finish);
            let final_tlen = self.b.use_var(tmp_len_var);
            let has_extra = self.b.icmp(IntCC::Ne, final_tlen, zero64);
            self.b.brif(has_extra, extra_apply, &[], extra_none, &[]);

            self.b.switch_to_block(extra_apply);
            let add_total = self.b.binary(BinaryOp::Iadd, tail_len, final_tlen);
            if !self.emit_vec_grow(vec_addr, ptr_off, cap_off, len_off, elem_ty, add_total)? {
                return Ok(false);
            }
            if elem_lay.size > 0 {
                let vptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vec_addr, ptr_off as i32);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let new_tail_start = self.b.binary(BinaryOp::Iadd, tail_start, final_tlen);
                let dst_tail_off = self.b.binary(BinaryOp::Imul, new_tail_start, es);
                let dst_tail_p = self.b.cast(CastOp::Bitcast, Type::Ptr, dst_tail_off);
                let dst_tail = self.b.binary(BinaryOp::Iadd, vptr, dst_tail_p);
                let src_tail_off = self.b.binary(BinaryOp::Imul, tail_start, es);
                let src_tail_p = self.b.cast(CastOp::Bitcast, Type::Ptr, src_tail_off);
                let src_tail = self.b.binary(BinaryOp::Iadd, vptr, src_tail_p);
                let tail_bytes = self.b.binary(BinaryOp::Imul, tail_len, es);
                let memmove = self.ctx.get_or_declare_func(
                    self.module,
                    "memmove",
                    Signature::new(&[Type::Ptr, Type::Ptr, Type::I64], &[Type::Ptr]),
                    Linkage::Import,
                    Visibility::Default,
                );
                self.b.call(memmove, &[dst_tail, src_tail, tail_bytes], &[Type::Ptr]);
                let tp = self.b.use_var(tmp_ptr_var);
                let extra_bytes = self.b.binary(BinaryOp::Imul, final_tlen, es);
                self.b.memcpy(src_tail, tp, extra_bytes);
                let tcap = self.b.use_var(tmp_cap_var);
                let cap_bytes = self.b.binary(BinaryOp::Imul, tcap, es);
                let align_v = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
                let Some(dealloc_fn) = self.alloc_import("__rust_dealloc") else {
                    return Ok(false);
                };
                self.b.call(dealloc_fn, &[tp, cap_bytes, align_v], &[]);
            }
            let total_len = self.b.binary(BinaryOp::Iadd, tail_start, add_total);
            self.b.store(MemFlags::aligned(8), total_len, vec_addr, len_off as i32);
            self.b.jump(drop_rep, &[]);

            self.b.switch_to_block(extra_none);
            let eq_len = self.b.binary(BinaryOp::Iadd, tail_start, tail_len);
            self.b.store(MemFlags::aligned(8), eq_len, vec_addr, len_off as i32);
            self.b.jump(drop_rep, &[]);

            self.b.switch_to_block(drop_rep);
            if self.needs_drop(sp.replace_ty)? {
                state.depth += 1;
                self.drop_glue_depth(replace_addr, sp.replace_ty, state)?;
                state.depth -= 1;
            }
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
        if k == K::Array {
            return self.can_inline_cmp_ty(self.world.tys.inner(ty));
        }
        if k.is_int() || matches!(k, K::Bool | K::Char) {
            return Ok(true);
        }
        if k.is_ref() {
            let inner = self.world.tys.inner(ty);
            if inner == Tys::STR || (self.world.tys.kind(inner) == K::Slice && self.world.tys.inner(inner) == Tys::U8) {
                return Ok(true);
            }
            if inner != ty && self.can_inline_cmp_ty(inner)? {
                return Ok(true);
            }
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

    fn collect_branch(&mut self, ret_ty: Ty) -> Option<CollectBranch> {
        if self.world.tys.kind(ret_ty) != K::Adt {
            return None;
        }
        let adt = self.world.tys.a(ret_ty);
        if self.world.prelude_def("Option", true) == Some(adt) {
            Some(CollectBranch {
                success: self.adt_variant_by_name(adt, "Some")?,
                failure: self.adt_variant_by_name(adt, "None")?,
                error_ty: None,
            })
        } else if self.world.prelude_def("Result", true) == Some(adt) {
            Some(CollectBranch {
                success: self.adt_variant_by_name(adt, "Ok")?,
                failure: self.adt_variant_by_name(adt, "Err")?,
                error_ty: Some(*self.world.tys.args_of(ret_ty).get(1)?),
            })
        } else {
            None
        }
    }

    fn vec_collect_target(&mut self, ret_ty: Ty, item_ty: Ty) -> Option<(Ty, Option<CollectBranch>, Ty)> {
        if self.world.tys.kind(ret_ty) != K::Adt {
            return None;
        }
        let adt = self.world.tys.a(ret_ty);
        let branch = self.collect_branch(ret_ty);
        let target = if branch.is_some() {
            self.world.tys.args_of(ret_ty).first().copied()?
        } else {
            ret_ty
        };
        if self.world.tys.kind(target) != K::Adt {
            return None;
        }
        let boxed = self.world.lang_def("owned_box") == Some(self.world.tys.a(target));
        let vec_def = self.world.prelude_def("Vec", true)?;
        let shared = self
            .rc_arc_layout(target)
            .ok()?
            .is_some_and(|ra| !ra.is_system && ra.slice_elem_ty.is_some());
        let vec_ty = if boxed || shared {
            let slice = *self.world.tys.args_of(target).first()?;
            if self.world.tys.kind(slice) != K::Slice || !self.uses_global_allocator(target) {
                return None;
            }
            let elem = self.world.tys.inner(slice);
            if let Some(glob) = self.world.path_def("alloc::alloc::Global") {
                let gty = self.world.tys.adt(glob, &[]);
                self.world.tys.adt(vec_def, &[elem, gty])
            } else {
                self.world.tys.adt(vec_def, &[elem])
            }
        } else if self.world.tys.a(target) == vec_def {
            target
        } else {
            return None;
        };
        let elem_ty = *self.world.tys.args_of(vec_ty).first()?;
        let expected = match branch {
            Some(CollectBranch { error_ty: Some(err), .. }) => self.world.tys.adt(adt, &[elem_ty, err]),
            Some(_) => self.world.tys.adt(adt, &[elem_ty]),
            None => elem_ty,
        };
        (item_ty == expected).then_some((vec_ty, branch, target))
    }

    fn collect_failure(&mut self, src: Place, ty: Ty, branch: CollectBranch, dst: Ty, expr: u32) -> R<V> {
        if let Some(error_ty) = branch.error_ty {
            let field = self.project_field_any(src, ty, branch.failure, 0, expr)?;
            let error = self.read(field, error_ty)?;
            self.construct(dst, branch.failure, &[error])
        } else {
            self.construct(dst, branch.failure, &[])
        }
    }

    fn shunt_inner(&mut self, ty: Ty) -> Option<Ty> {
        if self.world.tys.kind(ty) != K::Adt || !self.world.path_eq(self.world.tys.a(ty), "core::iter::adapters::GenericShunt") {
            return None;
        }
        let args = self.world.tys.args_of(ty);
        args.get(args.len().checked_sub(2)?).copied()
    }

    fn emit_shunt_next(&mut self, addr: Value, ty: Ty, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let Some(inner) = self.shunt_inner(ty) else {
            return Ok(None);
        };
        let Some((iter_off, _)) = self.adt_field_by_name(ty, "iter")? else {
            return Ok(None);
        };
        let Some((res_off, res_ref)) = self.adt_field_by_name(ty, "residual")? else {
            return Ok(None);
        };
        let Some(item) = self.iter_item_ty(inner)? else { return Ok(None) };
        let Some(branch) = self.collect_branch(item) else { return Ok(None) };
        let Some(opt) = self.collect_branch(ret_ty) else { return Ok(None) };
        let res_opt = self.world.tys.inner(res_ref);
        let residual = self.world.tys.arg(res_opt, 0);
        let next_ty = self.world.tys.adt(self.world.tys.a(ret_ty), &[item]);
        let ptr = self.ptr_add(addr, iter_off);
        let next = self
            .emit_iter_next(ptr, inner, next_ty, expr)?
            .ok_or(Error::Unsupported("fallible iterator", expr))?;
        let next = self.spill(next, next_ty)?;
        let more = self
            .variant_test(next, next_ty, opt.success)?
            .ok_or(Error::Unsupported("Option::Some", expr))?;
        let inspect = self.b.create_block();
        let done = self.b.create_block();
        let success = self.b.create_block();
        let failure = self.b.create_block();
        let join = self.b.create_block();
        let out = self.dest(ret_ty)?.ok_or(Error::Unsupported("iterator output", expr))?;
        self.b.brif(more, inspect, &[], done, &[]);
        self.b.switch_to_block(inspect);
        let value = self.project_field_any(next, next_ty, opt.success, 0, expr)?;
        let ok = self
            .variant_test(value, item, branch.success)?
            .ok_or(Error::Unsupported("fallible item", expr))?;
        self.b.brif(ok, success, &[], failure, &[]);
        self.b.switch_to_block(success);
        let field = self.project_field_any(value, item, branch.success, 0, expr)?;
        let item = self.read(field, self.world.tys.arg(item, 0))?;
        let some = self.construct(ret_ty, opt.success, &[item])?;
        self.store(out, some, ret_ty)?;
        self.b.jump(join, &[]);
        self.b.switch_to_block(failure);
        let item_ty = self.world.tys.arg(next_ty, 0);
        let error = self.collect_failure(value, item_ty, branch, residual, expr)?;
        let failed = self.construct(res_opt, opt.success, &[error])?;
        let dest = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, res_off as i32);
        if self.needs_drop(res_opt)? {
            let pad = self.cleanup_pad()?;
            self.drop_glue(dest, res_opt, pad)?;
        }
        self.store(Place::Mem(dest, None), failed, res_opt)?;
        self.b.jump(done, &[]);
        self.b.switch_to_block(done);
        let none = self.construct(ret_ty, opt.failure, &[])?;
        self.store(out, none, ret_ty)?;
        self.b.jump(join, &[]);
        self.b.switch_to_block(join);
        self.read(out, ret_ty).map(Some)
    }

    fn try_user_collect(&mut self, iter: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let Some(branch) = self.collect_branch(ret_ty) else {
            return Ok(None);
        };
        let dest_ty = self.world.tys.arg(ret_ty, 0);
        if self.world.tys.kind(dest_ty) != K::Adt || self.world.ext.def_src.contains_key(&self.world.tys.a(dest_ty)) {
            return Ok(None);
        }
        let Some(item) = self.iter_item_ty(iter.1)? else { return Ok(None) };
        let Some((elem, residual)) = self.world.try_parts(item) else {
            return Ok(None);
        };
        if self.world.tys.a(item) != self.world.tys.a(ret_ty) || self.world.try_parts(ret_ty) != Some((dest_ty, residual)) {
            return Ok(None);
        }
        let Some(shunt) = self.world.path_def("core::iter::adapters::GenericShunt") else {
            return Ok(None);
        };
        let shunt_ty = self.world.tys.adt(shunt, &[Tys::REGION, iter.1, residual]);
        let Some(from_iter) = self.world.prelude_def("FromIterator", true) else {
            return Ok(None);
        };
        let Some(method) = self.world.trait_method(from_iter, "from_iter") else {
            return Ok(None);
        };
        let Some((implementation, args)) = self.world.resolve_trait_call(method, &[dest_ty, elem, shunt_ty]) else {
            return Ok(None);
        };
        let args = self.world.tys.tuple(&args);
        if !self.can_call_iter_impl(implementation, args) {
            return Ok(None);
        }
        let abi = self.abi_for(implementation, args, expr)?;
        let Some(option) = self.world.prelude_def("Option", true) else {
            return Ok(None);
        };
        let res_ty = self.world.tys.adt(option, &[residual]);
        let Some(opt) = self.collect_branch(res_ty) else { return Ok(None) };
        let empty = self.construct(res_ty, opt.failure, &[])?;
        let state = self.spill(empty, res_ty)?;
        let addr = self.place_addr(state, res_ty, expr)?;
        let shunt = self.construct(shunt_ty, NONE, &[iter.0, V::Scalar(addr)])?;
        let depth = self.temps.len();
        self.temps.push(super::Owned::Temp { addr, ty: res_ty });
        let result = self.call_args(&abi, &[(shunt, shunt_ty)], dest_ty)?;
        self.temps.truncate(depth);
        let failed = self
            .variant_test(state, res_ty, opt.success)?
            .ok_or(Error::Unsupported("collection residual", expr))?;
        let success = self.b.create_block();
        let failure = self.b.create_block();
        let join = self.b.create_block();
        let out = self.dest(ret_ty)?.ok_or(Error::Unsupported("collection output", expr))?;
        self.b.brif(failed, failure, &[], success, &[]);
        self.b.switch_to_block(success);
        let complete = self.construct(ret_ty, branch.success, &[result])?;
        self.store(out, complete, ret_ty)?;
        self.b.jump(join, &[]);
        self.b.switch_to_block(failure);
        let field = self.project_field_any(state, res_ty, opt.success, 0, expr)?;
        let error = self.collect_failure(field, residual, branch, ret_ty, expr)?;
        self.store(out, error, ret_ty)?;
        if self.needs_drop(dest_ty)? {
            let partial = self.spill(result, dest_ty)?;
            let ptr = self.place_addr(partial, dest_ty, expr)?;
            self.temps.push(super::Owned::Temp { addr, ty: res_ty });
            let pad = self.cleanup_pad()?;
            self.temps.truncate(depth);
            self.drop_glue(ptr, dest_ty, pad)?;
        }
        self.b.jump(join, &[]);
        self.b.switch_to_block(join);
        self.read(out, ret_ty).map(Some)
    }

    fn emit_collect_into_vec(&mut self, iter: (V, Ty), elem_ty: Ty, vec_ty: Ty, expr: u32) -> R<Option<V>> {
        let Some((ptr_off, cap_off, len_off, _)) = self.vec_field_offsets(vec_ty)? else {
            return Ok(None);
        };
        let elem_lay = self.lay(elem_ty)?;
        if elem_lay.size != 0
            && (self.alloc_import("__rust_alloc").is_none()
                || self.alloc_import("__rust_realloc").is_none()
                || self.alloc_import("__rust_dealloc").is_none())
        {
            return Ok(None);
        }
        let vec_lay = self.lay(vec_ty)?;
        let vec_slot = self.slot(vec_lay.size.max(1), vec_lay.align)?;
        let dangling = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
        let zero = self.b.iconst(Type::I64, 0);
        let one = self.b.iconst(Type::I64, 1);
        self.b.store(MemFlags::aligned(8), dangling, vec_slot, ptr_off as i32);
        self.b.store(MemFlags::aligned(8), zero, vec_slot, cap_off as i32);
        self.b.store(MemFlags::aligned(8), zero, vec_slot, len_off as i32);
        self.emit_consume_iter(iter, elem_ty, expr, |this, item| {
            this.emit_vec_grow(vec_slot, ptr_off, cap_off, len_off, elem_ty, one)?;
            let len = this.b.load(Type::I64, MemFlags::aligned(8), vec_slot, len_off as i32);
            if elem_lay.size > 0 {
                let ptr = this.b.load(Type::Ptr, MemFlags::aligned(8), vec_slot, ptr_off as i32);
                let es = this.b.iconst(Type::I64, elem_lay.size as u128);
                let off = this.b.binary(BinaryOp::Imul, len, es);
                let off_p = this.b.cast(CastOp::Bitcast, Type::Ptr, off);
                let dst = this.b.binary(BinaryOp::Iadd, ptr, off_p);
                this.store(Place::Mem(dst, None), item, elem_ty)?;
            }
            let new_len = this.b.binary(BinaryOp::Iadd, len, one);
            this.b.store(MemFlags::aligned(8), new_len, vec_slot, len_off as i32);
            Ok(())
        })?;
        self.canonical_owned(vec_slot, vec_ty).map(Some)
    }

    fn try_lower_rc_arc_slice_from_iter(&mut self, iter: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let Some(ra) = self.rc_arc_layout(ret_ty)? else {
            return Ok(None);
        };
        let Some(elem_ty) = ra.slice_elem_ty else {
            return Ok(None);
        };
        if ra.is_system || ra.is_dyn {
            return Ok(None);
        }
        let Some(vec_def) = self.world.prelude_def("Vec", true) else {
            return Ok(None);
        };
        let vec_ty = if let Some(glob) = self.world.path_def("alloc::alloc::Global") {
            let gty = self.world.tys.adt(glob, &[]);
            self.world.tys.adt(vec_def, &[elem_ty, gty])
        } else {
            self.world.tys.adt(vec_def, &[elem_ty])
        };
        let Some(vec_val) = self.try_vec_from_iter(iter, elem_ty, vec_ty, expr)? else {
            return Ok(None);
        };
        self.try_lower_rc_arc_from(vec_val, vec_ty, ret_ty, expr)
    }

    fn try_vec_from_iter(&mut self, iter: (V, Ty), elem_ty: Ty, vec_ty: Ty, expr: u32) -> R<Option<V>> {
        let (iter, iter_ty) = if self.iter_item_ty(iter.1)? == Some(elem_ty) {
            iter
        } else if let Some(tr) = self.world.prelude_def("IntoIterator", true)
            && let Some(hash) = self.world.def_hash.get(&tr).copied()
            && let Some(ity) = self.world.normalize(hash, iter.1, "IntoIter")
            && self.iter_item_ty(ity)? == Some(elem_ty)
            && let Some(value) = self.try_lower_into_iter_val(iter.0, iter.1, ity)?
        {
            (value, ity)
        } else {
            return Ok(None);
        };
        self.emit_collect_into_vec((iter, iter_ty), elem_ty, vec_ty, expr)
    }

    fn emit_consume_iter(&mut self, iter: (V, Ty), item_ty: Ty, expr: u32, consume: impl FnOnce(&mut Self, V) -> R<()>) -> R<()> {
        self.emit_consume_until(iter, item_ty, expr, |this, item, _| consume(this, item))
    }

    fn emit_consume_until(
        &mut self,
        (iter, iter_ty): (V, Ty),
        item_ty: Ty,
        expr: u32,
        consume: impl FnOnce(&mut Self, V, nanorust_ir::Block) -> R<()>,
    ) -> R<()> {
        let opt_def = self.world.prelude_def("Option", true).ok_or(Error::Unsupported("Option", expr))?;
        let some = self
            .adt_variant_by_name(opt_def, "Some")
            .ok_or(Error::Unsupported("Option::Some", expr))?;
        let opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
        let addr = if self.lay(iter_ty)?.size == 0 {
            self.slot(1, 1)?
        } else {
            let place = self.spill(iter, iter_ty)?;
            self.place_addr(place, iter_ty, expr)?
        };
        let hdr = self.b.create_block();
        let body = self.b.create_block();
        let done = self.b.create_block();
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(hdr);
        let next = self
            .emit_iter_next(addr, iter_ty, opt_ty, expr)?
            .ok_or(Error::Unsupported("iterator next", expr))?;
        if !self.dead() {
            let place = self.spill(next, opt_ty)?;
            let has_item = self
                .variant_test(place, opt_ty, some)?
                .ok_or(Error::Unsupported("Option::Some", expr))?;
            self.b.brif(has_item, body, &[], done, &[]);
            self.b.switch_to_block(body);
            let field = self.project_field_any(place, opt_ty, some, 0, expr)?;
            let item = self.read(field, item_ty)?;
            consume(self, item, done)?;
            if !self.dead() {
                self.b.jump(hdr, &[]);
            }
        }
        self.b.switch_to_block(done);
        if self.needs_drop(iter_ty)? {
            let pad = self.cleanup_pad()?;
            self.drop_glue(addr, iter_ty, pad)?;
        }
        Ok(())
    }

    fn fuse_iter_offsets(&mut self, ty: Ty) -> R<Option<FuseIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt || self.world.path_small(self.world.tys.a(ty)) != "core::iter::adapters::fuse::Fuse" {
            return Ok(None);
        }
        let Some((iter_off, opt_ty)) = self.field_offset_by_name(ty, "iter")? else {
            return Ok(None);
        };
        if self.world.tys.kind(opt_ty) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(opt_ty)) {
            return Ok(None);
        }
        let Some(&inner_ty) = self.world.tys.args_of(opt_ty).first() else {
            return Ok(None);
        };
        Ok(Some(FuseIterOffsets {
            iter_off,
            opt_ty,
            inner_ty,
        }))
    }

    fn try_lower_iter_fuse(&mut self, recv: (V, Ty), ret_ty: Ty) -> R<Option<V>> {
        let Some(fuse) = self.fuse_iter_offsets(ret_ty)? else {
            return Ok(None);
        };
        if fuse.inner_ty != recv.1 {
            return Ok(None);
        }
        let opt_def = self.world.tys.a(fuse.opt_ty);
        let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
            return Ok(None);
        };
        let live = self.construct(fuse.opt_ty, some_v, &[recv.0])?;
        let lay = self.lay(ret_ty)?;
        let slot = self.slot(lay.size.max(1), lay.align)?;
        let field = self.ptr_add(slot, fuse.iter_off);
        self.store(Place::Mem(field, None), live, fuse.opt_ty)?;
        self.canonical_owned(slot, ret_ty).map(Some)
    }

    fn emit_fuse_next(&mut self, iter_addr: Value, fuse: &FuseIterOffsets, ret_ty: Ty, variants: (u32, u32), expr: u32) -> R<Option<V>> {
        let (some_v, none_v) = variants;
        let opt_def = self.world.tys.a(fuse.opt_ty);
        let (Some(live_v), Some(gone_v)) = (self.adt_variant_by_name(opt_def, "Some"), self.adt_variant_by_name(opt_def, "None")) else {
            return Ok(None);
        };
        let field = self.ptr_add(iter_addr, fuse.iter_off);
        let place = Place::Mem(field, None);
        let Some(is_live) = self.variant_test(place, fuse.opt_ty, live_v)? else {
            return Ok(None);
        };
        let dest = self.dest(ret_ty)?;
        let live_bb = self.b.create_block();
        let hit_bb = self.b.create_block();
        let exhausted_bb = self.b.create_block();
        let gone_bb = self.b.create_block();
        let join = self.b.create_block();
        self.b.brif(is_live, live_bb, &[], gone_bb, &[]);
        self.b.switch_to_block(live_bb);
        let payload = self.project_field_any(place, fuse.opt_ty, live_v, 0, expr)?;
        let payload_addr = self.place_addr(payload, fuse.inner_ty, expr)?;
        let Some(next) = self.emit_iter_next(payload_addr, fuse.inner_ty, ret_ty, expr)? else {
            return Ok(None);
        };
        if !self.dead() {
            let np = self.spill(next, ret_ty)?;
            let Some(is_item) = self.variant_test(np, ret_ty, some_v)? else {
                return Ok(None);
            };
            self.b.brif(is_item, hit_bb, &[], exhausted_bb, &[]);
            self.b.switch_to_block(hit_bb);
            let item = self.read(np, ret_ty)?;
            if let Some(d) = dest {
                self.store(d, item, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(exhausted_bb);
            if self.needs_drop(fuse.inner_ty)? {
                let pad = self.cleanup_pad()?;
                self.drop_glue(payload_addr, fuse.inner_ty, pad)?;
            }
            let cleared = self.construct(fuse.opt_ty, gone_v, &[])?;
            self.store(Place::Mem(field, None), cleared, fuse.opt_ty)?;
            self.b.jump(gone_bb, &[]);
        }
        self.b.switch_to_block(gone_bb);
        let none = self.construct(ret_ty, none_v, &[])?;
        if let Some(d) = dest {
            self.store(d, none, ret_ty)?;
        }
        self.b.jump(join, &[]);
        self.b.switch_to_block(join);
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    fn try_lower_result_map_by_ref(&mut self, map_error: bool, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let (recv_ty, op_ty) = (values[0].1, values[1].1);
        let Some(res_def) = self.world.prelude_def("Result", true) else {
            return Ok(None);
        };
        let is_result = |lower: &Self, ty: Ty| lower.world.tys.kind(ty) == K::Adt && lower.world.tys.a(ty) == res_def;
        if !is_result(self, recv_ty) || !is_result(self, ret_ty) || !self.world.tys.kind(op_ty).is_ref() {
            return Ok(None);
        }
        let mut callee = op_ty;
        while self.world.tys.kind(callee).is_ref() {
            callee = self.world.tys.inner(callee);
        }
        if !matches!(self.world.tys.kind(callee), K::Closure | K::FnDef | K::FnPtr) {
            return Ok(None);
        }
        let (Some(ok_v), Some(err_v)) = (self.adt_variant_by_name(res_def, "Ok"), self.adt_variant_by_name(res_def, "Err")) else {
            return Ok(None);
        };
        let index = usize::from(map_error);
        let (map_variant, pass_variant) = if map_error { (err_v, ok_v) } else { (ok_v, err_v) };
        let mapped_input = self.world.tys.arg(recv_ty, index);
        let mapped_output = self.world.tys.arg(ret_ty, index);
        let passed_input = self.world.tys.arg(recv_ty, 1 - index);
        let place = self.spill(values[0].0, recv_ty)?;
        let op_place = self.spill(values[1].0, op_ty)?;
        let op_addr = self.place_addr(op_place, op_ty, expr)?;
        let dest = self.dest(ret_ty)?;
        let pass = self.b.create_block();
        let apply = self.b.create_block();
        let join = self.b.create_block();
        if let Some(cond) = self.variant_test(place, recv_ty, map_variant)? {
            self.b.brif(cond, apply, &[], pass, &[]);
        } else {
            self.b.jump(apply, &[]);
        }
        self.b.switch_to_block(pass);
        let field = self.project_field_any(place, recv_ty, pass_variant, 0, expr)?;
        let value = self.read(field, passed_input)?;
        let passed = self.construct(ret_ty, pass_variant, &[value])?;
        if let Some(d) = dest {
            self.store(d, passed, ret_ty)?;
        }
        self.b.jump(join, &[]);
        self.b.switch_to_block(apply);
        let field = self.project_field_any(place, recv_ty, map_variant, 0, expr)?;
        let value = self.read(field, mapped_input)?;
        let mapped = self.call_iter_fn(op_addr, op_ty, &[(value, mapped_input)], mapped_output, expr)?;
        if !self.dead() {
            let wrapped = self.construct(ret_ty, map_variant, &[mapped])?;
            if let Some(d) = dest {
                self.store(d, wrapped, ret_ty)?;
            }
            self.b.jump(join, &[]);
        }
        self.b.switch_to_block(join);
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    fn try_lower_iter_find(&mut self, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let recv_ty = values[0].1;
        let pred_ty = values[1].1;
        if !matches!(self.world.tys.kind(pred_ty), K::Closure | K::FnPtr | K::FnDef) {
            return Ok(None);
        }
        let iter_ty = self.world.tys.inner(recv_ty);
        let Some(item_ty) = self.iter_item_ty(iter_ty)? else {
            return Ok(None);
        };
        let Some(opt_def) = self.world.prelude_def("Option", true) else {
            return Ok(None);
        };
        let item_opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
        if ret_ty != item_opt_ty {
            return Ok(None);
        }
        let (Some(some_v), Some(none_v)) = (self.adt_variant_by_name(opt_def, "Some"), self.adt_variant_by_name(opt_def, "None")) else {
            return Ok(None);
        };
        let iter_addr = self.scalar(values[0].0, recv_ty)?;
        let pred_place = self.spill(values[1].0, pred_ty)?;
        let pred_addr = self.place_addr(pred_place, pred_ty, expr)?;
        let item_ref_ty = self.world.tys.reference(item_ty, false);
        let dest = self.dest(ret_ty)?;
        let head = self.b.create_block();
        let test_bb = self.b.create_block();
        let hit_bb = self.b.create_block();
        let miss_bb = self.b.create_block();
        let none_bb = self.b.create_block();
        let join = self.b.create_block();
        self.b.jump(head, &[]);
        self.b.switch_to_block(head);
        let Some(next) = self.emit_iter_next(iter_addr, iter_ty, item_opt_ty, expr)? else {
            return Ok(None);
        };
        if !self.dead() {
            let np = self.spill(next, item_opt_ty)?;
            let Some(is_some) = self.variant_test(np, item_opt_ty, some_v)? else {
                return Ok(None);
            };
            self.b.brif(is_some, test_bb, &[], none_bb, &[]);
            self.b.switch_to_block(test_bb);
            let item_place = self.project_field_any(np, item_opt_ty, some_v, 0, expr)?;
            let item_addr = self.place_addr(item_place, item_ty, expr)?;
            let verdict = self.call_iter_fn(pred_addr, pred_ty, &[(V::Scalar(item_addr), item_ref_ty)], Tys::BOOL, expr)?;
            if !self.dead() {
                let keep = self.scalar(verdict, Tys::BOOL)?;
                self.b.brif(keep, hit_bb, &[], miss_bb, &[]);
                self.b.switch_to_block(hit_bb);
                let found = self.read(np, item_opt_ty)?;
                if let Some(d) = dest {
                    self.store(d, found, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(miss_bb);
                if self.needs_drop(item_ty)? {
                    let pad = self.cleanup_pad()?;
                    self.drop_glue(item_addr, item_ty, pad)?;
                }
                if !self.dead() {
                    self.b.jump(head, &[]);
                }
            }
        }
        self.b.switch_to_block(none_bb);
        let none = self.construct(ret_ty, none_v, &[])?;
        if let Some(d) = dest {
            self.store(d, none, ret_ty)?;
        }
        self.b.jump(join, &[]);
        self.b.switch_to_block(join);
        if self.needs_drop(pred_ty)? {
            let pad = self.cleanup_pad()?;
            self.drop_glue(pred_addr, pred_ty, pad)?;
        }
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    pub(super) fn try_lower_path_error_leaf(&mut self, def: u32, values: &[(V, Ty)], ret_ty: Ty) -> R<Option<V>> {
        if values.len() != 1 {
            return Ok(None);
        }
        let name = self.world.name(def).to_string();
        if name == "is_separator" && values[0].1 == Tys::CHAR && ret_ty == Tys::BOOL && self.world.path(def) == "std::path::is_separator" {
            let c = self.scalar(values[0].0, Tys::CHAR)?;
            let slash = self.b.iconst(Type::I32, b'/' as u128);
            let is_sep = self.b.icmp(IntCC::Eq, c, slash);
            return Ok(Some(V::Scalar(is_sep)));
        }
        let recv_ty = values[0].1;
        if name == "description"
            && self.world.tys.kind(recv_ty) == K::Ref
            && self.world.tys.kind(ret_ty) == K::Ref
            && self.world.tys.inner(ret_ty) == Tys::STR
            && self.world.path(def) == "core::error::Error::description"
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) != K::Dyn
        {
            let self_ty = self.world.tys.inner(recv_ty);
            let overridden = match self.world.resolve_trait_call(def, &[self_ty]) {
                Some((impl_fn, _)) => impl_fn != def,
                None => false,
            };
            if !overridden {
                let msg = b"description() is deprecated; use Display";
                let data = self.data(msg.to_vec());
                let ptr = self.b.data_addr(data, 0);
                let len = self.b.iconst(Type::I64, msg.len() as u128);
                return Ok(Some(V::Pair(ptr, len)));
            }
        }
        Ok(None)
    }

    pub(super) fn try_lower_iter_fmt_call(&mut self, def: u32, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if let Some(v) = self.try_lower_path_error_leaf(def, values, ret_ty)? {
            return Ok(Some(v));
        }
        if let Some(v) = self.try_lower_regex_stdlib(def, values, ret_ty, expr)? {
            return Ok(Some(v));
        }
        let name = self.world.name(def).to_string();
        if name == "new"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_eq(self.world.tys.a(ret_ty), "core::io::cursor::Cursor")
            && let Some((inner_off, inner)) = self.field_offset_by_name(ret_ty, "inner")?
            && inner == values[0].1
            && let Some((pos_off, pos_ty)) = self.field_offset_by_name(ret_ty, "pos")?
            && self.world.tys.kind(pos_ty) == K::U64
            && self.field_layout(ret_ty, NONE)?.1.len() == 2
        {
            let layout = self.lay(ret_ty)?;
            let cursor = self.slot(layout.size, layout.align)?;
            let data = self.ptr_add(cursor, inner_off);
            self.store(Place::Mem(data, None), values[0].0, inner)?;
            let zero = self.b.iconst(Type::I64, 0);
            self.b.store(MemFlags::aligned(8), zero, cursor, pos_off as i32);
            return self.canonical_owned(cursor, ret_ty).map(Some);
        }
        if name == "from_iter"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Vec", true) == Some(self.world.tys.a(ret_ty))
            && self.uses_global_allocator(ret_ty)
            && let Some(&elem_ty) = self.world.tys.args_of(ret_ty).first()
        {
            return self.try_vec_from_iter(values[0], elem_ty, ret_ty, expr);
        }
        if name == "from_iter"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && let Some(v) = self.try_lower_rc_arc_slice_from_iter(values[0], ret_ty, expr)?
        {
            return Ok(Some(v));
        }
        if matches!(name.as_str(), "scan" | "chunk_by" | "sum") && !values.is_empty() {
            return self.try_lower_iter_fmt_method(def, values, ret_ty, expr);
        }
        if name == "empty" && values.is_empty() && self.empty_iter_item(ret_ty).is_some() {
            return Ok(Some(V::Zst));
        }
        if name == "repeat"
            && values.len() == 1
            && let Some((_, elem_ty)) = self.repeat_element(ret_ty)?
            && values[0].1 == elem_ty
        {
            return self.construct(ret_ty, NONE, &[values[0].0]).map(Some);
        }
        if name == "once_with"
            && values.len() == 1
            && let Some((_, option, function)) = self.once_with_field(ret_ty)?
            && function == values[0].1
            && let Some(some) = self.adt_variant_by_name(self.world.tys.a(option), "Some")
        {
            let state = self.construct(option, some, &[values[0].0])?;
            return self.construct(ret_ty, NONE, &[state]).map(Some);
        }
        if name == "repeat_with"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "core::iter::sources::repeat_with::RepeatWith"
        {
            return self.construct(ret_ty, NONE, &[values[0].0]).map(Some);
        }
        if name == "repeat_n"
            && values.len() == 2
            && values[1].1 == Tys::USIZE
            && let Some(r) = self.repeat_n_iter_offsets(ret_ty)?
            && values[0].1 == r.elem_ty
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
            && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
        {
            let count = self.scalar(values[1].0, Tys::USIZE)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size, lay.align)?;
            let opt_place = Place::Mem(self.ptr_add(slot, r.inner_off), None);
            let elem_p = self.spill(values[0].0, r.elem_ty)?;
            let elem_addr = self.place_addr(elem_p, r.elem_ty, expr)?;
            let zero = self.b.iconst(Type::I64, 0);
            let is_zero = self.b.icmp(IntCC::Eq, count, zero);
            let zero_bb = self.b.create_block();
            let nz_bb = self.b.create_block();
            let done_bb = self.b.create_block();
            self.b.brif(is_zero, zero_bb, &[], nz_bb, &[]);

            self.b.switch_to_block(zero_bb);
            if self.needs_drop(r.elem_ty)? {
                self.drop_glue(elem_addr, r.elem_ty, None)?;
            }
            if !self.dead() {
                let none_v_val = self.construct(r.opt_ty, none_v, &[])?;
                self.store(opt_place, none_v_val, r.opt_ty)?;
                self.b.jump(done_bb, &[]);
            }

            self.b.switch_to_block(nz_bb);
            let inner_lay = self.lay(r.inner_ty)?;
            let inner_slot = self.slot(inner_lay.size, inner_lay.align)?;
            self.b.store(MemFlags::aligned(8), count, inner_slot, r.count_off as i32);
            let ev = self.read(Place::Mem(elem_addr, None), r.elem_ty)?;
            let dst_e = self.ptr_add(inner_slot, r.elem_off);
            self.store(Place::Mem(dst_e, None), ev, r.elem_ty)?;
            let iv = self.read(Place::Mem(inner_slot, None), r.inner_ty)?;
            let some_v_val = self.construct(r.opt_ty, some_v, &[iv])?;
            self.store(opt_place, some_v_val, r.opt_ty)?;
            self.b.jump(done_bb, &[]);

            self.b.switch_to_block(done_bb);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if matches!(name.as_str(), "escape_default" | "escape_ascii")
            && values.len() == 1
            && values[0].1 == Tys::U8
            && let Some(ed) = self.escape_default_offsets(ret_ty)?
        {
            let b = self.scalar(values[0].0, Tys::U8)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size, lay.align)?;
            let data = self.ptr_add(slot, ed.data_off);
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            let two8 = self.b.iconst(Type::I8, 2);
            let four8 = self.b.iconst(Type::I8, 4);
            let bslash = self.b.iconst(Type::I8, 0x5c);
            self.b.store(MemFlags::aligned(1), zero8, slot, ed.start_off as i32);

            let check_tab = self.b.create_block();
            let check_cr = self.b.create_block();
            let check_nl = self.b.create_block();
            let check_bs = self.b.create_block();
            let check_sq = self.b.create_block();
            let check_dq = self.b.create_block();
            let check_print = self.b.create_block();
            let emit_esc2 = self.b.create_block();
            let emit_raw = self.b.create_block();
            let emit_hex = self.b.create_block();
            let done_bb = self.b.create_block();
            let esc_ch = self.b.declare_var(Type::I8);
            self.b.jump(check_tab, &[]);

            let cases: [(nanorust_ir::Block, nanorust_ir::Block, u8, u8); 6] = [
                (check_tab, check_cr, 0x09, b't'),
                (check_cr, check_nl, 0x0d, b'r'),
                (check_nl, check_bs, 0x0a, b'n'),
                (check_bs, check_sq, 0x5c, 0x5c),
                (check_sq, check_dq, 0x27, 0x27),
                (check_dq, check_print, 0x22, 0x22),
            ];
            for (cur_bb, nxt_bb, match_b, out_b) in cases {
                self.b.switch_to_block(cur_bb);
                let mb = self.b.iconst(Type::I8, match_b as u128);
                let ob = self.b.iconst(Type::I8, out_b as u128);
                self.b.def_var(esc_ch, ob);
                let eq = self.b.icmp(IntCC::Eq, b, mb);
                self.b.brif(eq, emit_esc2, &[], nxt_bb, &[]);
            }

            self.b.switch_to_block(check_print);
            let c20 = self.b.iconst(Type::I8, 0x20);
            let c7e = self.b.iconst(Type::I8, 0x7e);
            let ge20 = self.b.icmp(IntCC::Uge, b, c20);
            let le7e = self.b.icmp(IntCC::Ule, b, c7e);
            let is_print = self.b.binary(BinaryOp::Band, ge20, le7e);
            self.b.brif(is_print, emit_raw, &[], emit_hex, &[]);

            self.b.switch_to_block(emit_esc2);
            self.b.store(MemFlags::aligned(1), bslash, data, 0);
            let ecv = self.b.use_var(esc_ch);
            self.b.store(MemFlags::aligned(1), ecv, data, 1);
            self.b.store(MemFlags::aligned(1), two8, slot, ed.end_off as i32);
            self.b.jump(done_bb, &[]);

            self.b.switch_to_block(emit_raw);
            self.b.store(MemFlags::aligned(1), b, data, 0);
            self.b.store(MemFlags::aligned(1), one8, slot, ed.end_off as i32);
            self.b.jump(done_bb, &[]);

            self.b.switch_to_block(emit_hex);
            let ch_x = self.b.iconst(Type::I8, b'x' as u128);
            let s4 = self.b.iconst(Type::I8, 4);
            let m0f = self.b.iconst(Type::I8, 0x0f);
            let c10 = self.b.iconst(Type::I8, 10);
            let c0 = self.b.iconst(Type::I8, b'0' as u128);
            let ca = self.b.iconst(Type::I8, (b'a' - 10) as u128);
            let hi_n = self.b.binary(BinaryOp::Ushr, b, s4);
            let lo_n = self.b.binary(BinaryOp::Band, b, m0f);
            let hi_lt = self.b.icmp(IntCC::Ult, hi_n, c10);
            let hi_d = self.b.binary(BinaryOp::Iadd, hi_n, c0);
            let hi_a = self.b.binary(BinaryOp::Iadd, hi_n, ca);
            let hi_c = self.b.select(hi_lt, hi_d, hi_a);
            let lo_lt = self.b.icmp(IntCC::Ult, lo_n, c10);
            let lo_d = self.b.binary(BinaryOp::Iadd, lo_n, c0);
            let lo_a = self.b.binary(BinaryOp::Iadd, lo_n, ca);
            let lo_c = self.b.select(lo_lt, lo_d, lo_a);
            self.b.store(MemFlags::aligned(1), bslash, data, 0);
            self.b.store(MemFlags::aligned(1), ch_x, data, 1);
            self.b.store(MemFlags::aligned(1), hi_c, data, 2);
            self.b.store(MemFlags::aligned(1), lo_c, data, 3);
            self.b.store(MemFlags::aligned(1), four8, slot, ed.end_off as i32);
            self.b.jump(done_bb, &[]);

            self.b.switch_to_block(done_bb);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "discriminant"
            && values.len() == 1
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "core::mem::Discriminant"
        {
            let target = self.world.tys.inner(values[0].1);
            let dlay = self.lay(ret_ty)?;
            if dlay.size == 0 {
                return Ok(Some(V::Zst));
            }
            if self.world.tys.kind(target) == K::Adt
                && self.world.kind(self.world.tys.a(target)) == DefKind::Enum
                && let Repr::Scalar(dscalar) = dlay.repr
            {
                let d_ir = ir_scalar(dscalar);
                let adt = self.world.tys.a(target);
                self.world.load_adt(adt);
                let tlay = self.lay(target)?;
                let variants = self.world.def_variants[adt as usize].clone();
                let Some((tag, offset, encoding)) = tlay.tag else {
                    let discr = if tlay.variant != NONE && (tlay.variant as usize) < variants.len() {
                        self.world.def_discr[variants[tlay.variant as usize] as usize]
                    } else {
                        0
                    };
                    return Ok(Some(V::Scalar(self.b.iconst(d_ir, discr))));
                };
                let v_ptr = self.scalar(values[0].0, values[0].1)?;
                let tag_ty = ir_scalar(tag);
                let raw = self
                    .b
                    .load(tag_ty, MemFlags::aligned(tag.prim.bytes().min(tlay.align)), v_ptr, offset as i32);
                match encoding {
                    Encoding::Direct => {
                        return Ok(Some(V::Scalar(raw)));
                    }
                    Encoding::Niche { untagged, lo, hi, start } => {
                        let start_v = self.b.iconst(tag_ty, start);
                        let rel = self.b.binary(BinaryOp::Isub, raw, start_v);
                        let span = self.b.iconst(tag_ty, (hi - lo) as u128);
                        let is_untagged = self.b.icmp(IntCC::Ugt, rel, span);
                        let untagged_discr = if (untagged as usize) < variants.len() {
                            self.world.def_discr[variants[untagged as usize] as usize]
                        } else {
                            0
                        };
                        let untagged_v = self.b.iconst(tag_ty, untagged_discr);
                        let linear = (lo..=hi)
                            .all(|i| (i as usize) < variants.len() && self.world.def_discr[variants[i as usize] as usize] == i as u128);
                        let tagged_v = if linear {
                            let lo_v = self.b.iconst(tag_ty, lo as u128);
                            self.b.binary(BinaryOp::Iadd, rel, lo_v)
                        } else {
                            let mut acc = self.b.iconst(
                                tag_ty,
                                if (lo as usize) < variants.len() {
                                    self.world.def_discr[variants[lo as usize] as usize]
                                } else {
                                    0
                                },
                            );
                            for idx in (lo + 1)..=hi {
                                if (idx as usize) < variants.len() {
                                    let k = self.b.iconst(tag_ty, (idx - lo) as u128);
                                    let eq = self.b.icmp(IntCC::Eq, rel, k);
                                    let dv = self.b.iconst(tag_ty, self.world.def_discr[variants[idx as usize] as usize]);
                                    acc = self.b.select(eq, dv, acc);
                                }
                            }
                            acc
                        };
                        let res = self.b.select(is_untagged, untagged_v, tagged_v);
                        return Ok(Some(V::Scalar(res)));
                    }
                }
            }
        }
        if name == "empty" && values.is_empty() && self.empty_iter_item(ret_ty).is_some() {
            return Ok(Some(V::Zst));
        }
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
                self.world.path_small(self.world.tys.a(ret_ty)).as_str(),
                "alloc::collections::binary_heap::BinaryHeap" | "alloc::collections::BinaryHeap"
            )
        {
            self.world.load_adt(self.world.tys.a(ret_ty));
            if let Some((data_off, vec_ty)) = self.adt_field_by_name(ret_ty, "data")?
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
        }
        if name == "with_capacity"
            && values.len() == 1
            && values[0].1 == Tys::USIZE
            && self.world.tys.kind(ret_ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(ret_ty)).as_str(),
                "alloc::collections::binary_heap::BinaryHeap" | "alloc::collections::BinaryHeap"
            )
        {
            self.world.load_adt(self.world.tys.a(ret_ty));
            if let Some((data_off, vec_ty)) = self.adt_field_by_name(ret_ty, "data")?
                && let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(vec_ty)?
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
                let lay = self.lay(ret_ty)?;
                let slot = self.slot(lay.size.max(1), lay.align)?;
                let dptr = self.ptr_add(slot, data_off);
                let cap_v = self.scalar(values[0].0, Tys::USIZE)?;
                let zero = self.b.iconst(Type::I64, 0);
                let dangling = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
                if elem_lay.size == 0 {
                    self.b.store(MemFlags::aligned(8), dangling, dptr, ptr_off as i32);
                    self.b.store(MemFlags::aligned(8), zero, dptr, cap_off as i32);
                    self.b.store(MemFlags::aligned(8), zero, dptr, len_off as i32);
                } else {
                    let alloc_fn = alloc_fn.expect("alloc_fn checked");
                    let has_cap = self.b.icmp(IntCC::Ne, cap_v, zero);
                    let alloc_bb = self.b.create_block();
                    let empty_bb = self.b.create_block();
                    let done_bb = self.b.create_block();
                    self.b.brif(has_cap, alloc_bb, &[], empty_bb, &[]);
                    self.b.switch_to_block(alloc_bb);
                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                    let bytes = self.b.binary(BinaryOp::Imul, cap_v, es);
                    let align = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
                    let buf = self.b.call(alloc_fn, &[bytes, align], &[Type::Ptr])[0];
                    self.b.store(MemFlags::aligned(8), buf, dptr, ptr_off as i32);
                    self.b.store(MemFlags::aligned(8), cap_v, dptr, cap_off as i32);
                    self.b.store(MemFlags::aligned(8), zero, dptr, len_off as i32);
                    self.b.jump(done_bb, &[]);
                    self.b.switch_to_block(empty_bb);
                    self.b.store(MemFlags::aligned(8), dangling, dptr, ptr_off as i32);
                    self.b.store(MemFlags::aligned(8), zero, dptr, cap_off as i32);
                    self.b.store(MemFlags::aligned(8), zero, dptr, len_off as i32);
                    self.b.jump(done_bb, &[]);
                    self.b.switch_to_block(done_bb);
                }
                return self.canonical_owned(slot, ret_ty).map(Some);
            }
        }
        let _ = expr;
        Ok(None)
    }

    fn debug_entries(&mut self, builder: (V, Ty), iter: (V, Ty), expr: u32) -> R<Option<V>> {
        let builder_ty = self.world.tys.inner(builder.1);
        if self.world.tys.kind(builder_ty) != K::Adt {
            return Ok(None);
        }
        let bpath = self.world.path_small(self.world.tys.a(builder_ty));
        let is_map = bpath == "core::fmt::builders::DebugMap";
        if !is_map && !matches!(bpath.as_str(), "core::fmt::builders::DebugList" | "core::fmt::builders::DebugSet") {
            return Ok(None);
        }
        let (iter, item_ty, trait_next) = if let Some(item) = self.iter_item_ty(iter.1)? {
            (iter, item, None)
        } else if let Some((next_fn, next_args, item)) = self.concrete_iter_method(iter.1, "core::iter::traits::iterator::Iterator", "next")
        {
            (iter, item, Some((next_fn, next_args)))
        } else if let Some(tr) = self.world.prelude_def("IntoIterator", true)
            && let Some(hash) = self.world.def_hash.get(&tr).copied()
            && let Some(ty) = self.world.normalize(hash, iter.1, "IntoIter")
            && let Some(item) = self.iter_item_ty(ty)?
            && let Some(value) = self.try_lower_into_iter_val(iter.0, iter.1, ty)?
        {
            ((value, ty), item, None)
        } else {
            return Ok(None);
        };
        let Some(&(entry, _)) = self.world.ext_methods(builder_ty, "entry", true).first() else {
            return Ok(None);
        };
        let signature = self.world.ext_def_ty(entry);
        let sig_args = self.world.tys.args_of(signature);
        let Some(&debug_ref) = sig_args.get(1) else {
            return Ok(None);
        };
        if self.world.tys.kind(debug_ref) != K::Ref || self.world.tys.kind(self.world.tys.inner(debug_ref)) != K::Dyn {
            return Ok(None);
        }
        let dyn_id = self.world.tys.a(self.world.tys.inner(debug_ref));
        let args = self.world.tys.args_small(builder_ty);
        let args = self.world.tys.tuple(&args);
        let abi = self.abi_for(entry, args, expr)?;
        if is_map {
            if self.world.tys.kind(item_ty) != K::Tuple || self.world.tys.args_of(item_ty).len() != 2 {
                return Ok(None);
            }
            let k_ty = self.world.tys.arg(item_ty, 0);
            let v_ty = self.world.tys.arg(item_ty, 1);
            let kv = self.ensure_vtable(k_ty, dyn_id, expr)?;
            let vv = self.ensure_vtable(v_ty, dyn_id, expr)?;
            let kv_ptr = self.b.data_addr(kv, 0);
            let vv_ptr = self.b.data_addr(vv, 0);
            let emit_pair = |this: &mut Self, item: V| -> R<()> {
                let place = this.spill(item, item_ty)?;
                let kp = this.project_field_any(place, item_ty, NONE, 0, expr)?;
                let vp = this.project_field_any(place, item_ty, NONE, 1, expr)?;
                let kaddr = this.place_addr(kp, k_ty, expr)?;
                let vaddr = this.place_addr(vp, v_ty, expr)?;
                this.call_args(
                    &abi,
                    &[builder, (V::Pair(kaddr, kv_ptr), debug_ref), (V::Pair(vaddr, vv_ptr), debug_ref)],
                    builder.1,
                )?;
                if !this.dead() && this.needs_drop(item_ty)? {
                    let addr = this.place_addr(place, item_ty, expr)?;
                    let pad = this.cleanup_pad()?;
                    this.drop_glue(addr, item_ty, pad)?;
                }
                Ok(())
            };
            if let Some((next_fn, next_args)) = trait_next {
                let Some(opt_def) = self.world.prelude_def("Option", true) else {
                    return Ok(None);
                };
                let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
                    return Ok(None);
                };
                let opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
                let it_place = self.spill(iter.0, iter.1)?;
                let it_addr = self.place_addr(it_place, iter.1, expr)?;
                let iter_mut_ref = self.world.tys.reference(iter.1, true);
                let next_abi = self.abi_for(next_fn, next_args, expr)?;
                let head = self.b.create_block();
                let body = self.b.create_block();
                let done = self.b.create_block();
                self.b.jump(head, &[]);
                self.b.switch_to_block(head);
                let next_v = self.call_args(&next_abi, &[(V::Scalar(it_addr), iter_mut_ref)], opt_ty)?;
                if !self.dead() {
                    let next_place = self.spill(next_v, opt_ty)?;
                    let is_some = self
                        .variant_test(next_place, opt_ty, some_v)?
                        .ok_or(Error::Unsupported("Option::Some", expr))?;
                    self.b.brif(is_some, body, &[], done, &[]);
                    self.b.switch_to_block(body);
                    let payload = self.project_field_any(next_place, opt_ty, some_v, 0, expr)?;
                    let item = self.read(payload, item_ty)?;
                    emit_pair(self, item)?;
                    if !self.dead() {
                        self.b.jump(head, &[]);
                    }
                }
                self.b.switch_to_block(done);
                if self.needs_drop(iter.1)? {
                    let pad = self.cleanup_pad()?;
                    self.drop_glue(it_addr, iter.1, pad)?;
                }
            } else {
                self.emit_consume_iter(iter, item_ty, expr, emit_pair)?;
            }
            return Ok(Some(builder.0));
        }
        let vtable = self.ensure_vtable(item_ty, dyn_id, expr)?;
        let vtable_ptr = self.b.data_addr(vtable, 0);
        if let Some((next_fn, next_args)) = trait_next {
            let Some(opt_def) = self.world.prelude_def("Option", true) else {
                return Ok(None);
            };
            let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
                return Ok(None);
            };
            let opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
            let it_place = self.spill(iter.0, iter.1)?;
            let it_addr = self.place_addr(it_place, iter.1, expr)?;
            let iter_mut_ref = self.world.tys.reference(iter.1, true);
            let next_abi = self.abi_for(next_fn, next_args, expr)?;
            let head = self.b.create_block();
            let body = self.b.create_block();
            let done = self.b.create_block();
            self.b.jump(head, &[]);
            self.b.switch_to_block(head);
            let next_v = self.call_args(&next_abi, &[(V::Scalar(it_addr), iter_mut_ref)], opt_ty)?;
            if !self.dead() {
                let next_place = self.spill(next_v, opt_ty)?;
                let is_some = self
                    .variant_test(next_place, opt_ty, some_v)?
                    .ok_or(Error::Unsupported("Option::Some", expr))?;
                self.b.brif(is_some, body, &[], done, &[]);
                self.b.switch_to_block(body);
                let payload = self.project_field_any(next_place, opt_ty, some_v, 0, expr)?;
                let item = self.read(payload, item_ty)?;
                let place = self.spill(item, item_ty)?;
                let addr = self.place_addr(place, item_ty, expr)?;
                self.call_args(&abi, &[builder, (V::Pair(addr, vtable_ptr), debug_ref)], builder.1)?;
                if !self.dead() && self.needs_drop(item_ty)? {
                    let pad = self.cleanup_pad()?;
                    self.drop_glue(addr, item_ty, pad)?;
                }
                if !self.dead() {
                    self.b.jump(head, &[]);
                }
            }
            self.b.switch_to_block(done);
            if self.needs_drop(iter.1)? {
                let pad = self.cleanup_pad()?;
                self.drop_glue(it_addr, iter.1, pad)?;
            }
        } else {
            self.emit_consume_iter(iter, item_ty, expr, |this, item| {
                let place = this.spill(item, item_ty)?;
                let addr = this.place_addr(place, item_ty, expr)?;
                this.call_args(&abi, &[builder, (V::Pair(addr, vtable_ptr), debug_ref)], builder.1)?;
                if !this.dead() && this.needs_drop(item_ty)? {
                    let pad = this.cleanup_pad()?;
                    this.drop_glue(addr, item_ty, pad)?;
                }
                Ok(())
            })?;
        }
        Ok(Some(builder.0))
    }

    fn emit_zip_tra_iter_len(&mut self, addr: Value, ty: Ty) -> R<Value> {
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
        if self.world.tys.kind(ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ty)) == "core::ops::range::Range"
            && let Some((s_off, elem_ty)) = self.field_offset_by_name(ty, "start")?
            && let Some((e_off, _)) = self.field_offset_by_name(ty, "end")?
            && self.world.tys.kind(elem_ty).is_int()
        {
            let s_addr = self.ptr_add(addr, s_off);
            let e_addr = self.ptr_add(addr, e_off);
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
            return Ok(if st == Type::I64 {
                raw
            } else {
                self.b.cast(CastOp::Zext, Type::I64, raw)
            });
        }
        if self.world.tys.kind(ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ty)) == "core::ops::range::RangeInclusive"
            && let Some((s_off, elem_ty)) = self.field_offset_by_name(ty, "start")?
            && let Some((e_off, _)) = self.field_offset_by_name(ty, "end")?
            && let Some((ex_off, _)) = self.field_offset_by_name(ty, "exhausted")?
            && self.world.tys.kind(elem_ty).is_int()
        {
            let s_addr = self.ptr_add(addr, s_off);
            let e_addr = self.ptr_add(addr, e_off);
            let sv = self.read(Place::Mem(s_addr, None), elem_ty)?;
            let ev = self.read(Place::Mem(e_addr, None), elem_ty)?;
            let s = self.scalar(sv, elem_ty)?;
            let e = self.scalar(ev, elem_ty)?;
            let ex = self.b.load(Type::I8, MemFlags::aligned(1), addr, ex_off as i32);
            let z8 = self.b.iconst(Type::I8, 0);
            let not_ex = self.b.icmp(IntCC::Eq, ex, z8);
            let signed = self.world.tys.kind(elem_ty).is_signed();
            let cc = if signed { IntCC::Sle } else { IntCC::Ule };
            let le = self.b.icmp(cc, s, e);
            let has = self.b.binary(BinaryOp::Band, not_ex, le);
            let st = match self.world.tys.kind(elem_ty) {
                K::I8 | K::U8 => Type::I8,
                K::I16 | K::U16 => Type::I16,
                K::I32 | K::U32 => Type::I32,
                _ => Type::I64,
            };
            let diff = self.b.binary(BinaryOp::Isub, e, s);
            let diff64 = if st == Type::I64 {
                diff
            } else {
                self.b.cast(CastOp::Zext, Type::I64, diff)
            };
            let one64 = self.b.iconst(Type::I64, 1);
            let zero64 = self.b.iconst(Type::I64, 0);
            let inc = self.b.binary(BinaryOp::Iadd, diff64, one64);
            return Ok(self.b.select(has, inc, zero64));
        }
        let Some((_, _, idx_off, len_off, _, _)) = self.zip_iter_offsets(ty)? else {
            unreachable!("tra_iter_item_ty verified");
        };
        let idx = self.b.load(Type::I64, MemFlags::aligned(8), addr, idx_off as i32);
        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
        Ok(self.b.binary(BinaryOp::Isub, len, idx))
    }

    fn is_cow_str(&mut self, ty: Ty) -> bool {
        self.world.tys.kind(ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ty)) == "alloc::borrow::Cow"
            && self.world.tys.args_of(ty).last() == Some(&Tys::STR)
    }

    #[inline(never)]
    fn emit_cow_str_parts(&mut self, item: V, cow_ty: Ty, expr: u32) -> R<(Value, Value, Value)> {
        let def = self.world.tys.a(cow_ty);
        let (Some(borrowed), Some(owned)) = (self.adt_variant_by_name(def, "Borrowed"), self.adt_variant_by_name(def, "Owned")) else {
            return Err(Error::Unsupported("Cow variants", expr));
        };
        let (_, owned_ftys) = self.field_layout(cow_ty, owned)?;
        let Some(&raw_owned_ty) = owned_ftys.first() else {
            return Err(Error::Unsupported("Cow owned field", expr));
        };
        let owned_ty = self.world.normalize_deep(raw_owned_ty);
        let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(owned_ty)? else {
            return Err(Error::Unsupported("Cow owned layout", expr));
        };
        let place = self.spill(item, cow_ty)?;
        let cow_addr = self.place_addr(place, cow_ty, expr)?;
        let is_borrowed = self
            .variant_test(place, cow_ty, borrowed)?
            .ok_or(Error::Unsupported("Cow::Borrowed", expr))?;
        let borrowed_bb = self.b.create_block();
        let owned_bb = self.b.create_block();
        let join = self.b.create_block();
        let ptr = self.b.append_block_param(join, Type::Ptr);
        let len = self.b.append_block_param(join, Type::I64);
        self.b.brif(is_borrowed, borrowed_bb, &[], owned_bb, &[]);
        self.b.switch_to_block(borrowed_bb);
        let str_ref = self.world.tys.reference(Tys::STR, false);
        let field = self.project_field_any(place, cow_ty, borrowed, 0, expr)?;
        let text = self.read(field, str_ref)?;
        let (text_ptr, text_len) = self.pair(text, str_ref)?;
        self.b.jump(join, &[text_ptr, text_len]);
        self.b.switch_to_block(owned_bb);
        let field = self.project_field_any(place, cow_ty, owned, 0, expr)?;
        let string_addr = self.place_addr(field, owned_ty, expr)?;
        let owned_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), string_addr, ptr_off as i32);
        let owned_len = self.b.load(Type::I64, MemFlags::aligned(8), string_addr, len_off as i32);
        self.b.jump(join, &[owned_ptr, owned_len]);
        self.b.switch_to_block(join);
        Ok((ptr, len, cow_addr))
    }

    #[inline(never)]
    fn try_lower_vec_extend_into_iter(&mut self, values: &[(V, Ty)], expr: u32) -> R<Option<V>> {
        let recv_ty = values[0].1;
        if self.world.tys.kind(recv_ty) != K::RefMut {
            return Ok(None);
        }
        let vec_ty = self.world.tys.inner(recv_ty);
        if self.world.tys.kind(vec_ty) != K::Adt || self.world.prelude_def("Vec", true) != Some(self.world.tys.a(vec_ty)) {
            return Ok(None);
        }
        let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(vec_ty)? else {
            return Ok(None);
        };
        let source_ty = values[1].1;
        if self.iter_item_ty(source_ty)?.is_some() {
            return Ok(None);
        }
        let Some((into_ty, item_ty)) = self.world.for_types(source_ty) else {
            return Ok(None);
        };
        if item_ty != elem_ty || self.iter_item_ty(into_ty)? != Some(elem_ty) {
            return Ok(None);
        }
        let elem_lay = self.lay(elem_ty)?;
        if elem_lay.size > 0 && (self.alloc_import("__rust_alloc").is_none() || self.alloc_import("__rust_realloc").is_none()) {
            return Ok(None);
        }
        let Some(iter) = self.try_lower_into_iter_val(values[1].0, source_ty, into_ty)? else {
            return Ok(None);
        };
        let addr = self.scalar(values[0].0, recv_ty)?;
        let one = self.b.iconst(Type::I64, 1);
        self.emit_consume_iter((iter, into_ty), elem_ty, expr, |this, item| {
            this.emit_vec_grow(addr, ptr_off, cap_off, len_off, elem_ty, one)?;
            let len = this.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
            if elem_lay.size > 0 {
                let ptr = this.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                let size = this.b.iconst(Type::I64, elem_lay.size as u128);
                let byte_off = this.b.binary(BinaryOp::Imul, len, size);
                let byte_off = this.b.cast(CastOp::Bitcast, Type::Ptr, byte_off);
                let dst = this.b.binary(BinaryOp::Iadd, ptr, byte_off);
                this.store(Place::Mem(dst, None), item, elem_ty)?;
            }
            let new_len = this.b.binary(BinaryOp::Iadd, len, one);
            this.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
            Ok(())
        })?;
        Ok(Some(V::Zst))
    }

    #[inline(never)]
    fn try_lower_collect_vec_deque(&mut self, collect_def: u32, iter: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if self.world.tys.kind(ret_ty) == K::Adt {
            let outer_adt = self.world.tys.a(ret_ty);
            let is_opt = self.world.prelude_def("Option", true) == Some(outer_adt);
            let is_res = self.world.prelude_def("Result", true) == Some(outer_adt);
            if (is_opt || is_res)
                && let Some(&inner_dq) = self.world.tys.args_of(ret_ty).first()
                && let Some((head_off, len_off, ptr_off, cap_off, elem_ty)) = self.vec_deque_field_offsets(inner_dq)?
                && self.uses_global_allocator(inner_dq)
                && let (Some(vec_def), Some(global_def)) =
                    (self.world.prelude_def("Vec", true), self.world.path_def("alloc::alloc::Global"))
            {
                let global_ty = self.world.tys.adt(global_def, &[]);
                let vec_ty = self.world.tys.adt(vec_def, &[elem_ty, global_ty]);
                if let Some((src_ptr, src_cap, src_len, _)) = self.vec_field_offsets(vec_ty)? {
                    let wrapped_vec_ty = if is_opt {
                        self.world.tys.adt(outer_adt, &[vec_ty])
                    } else {
                        let err_ty = self.world.tys.arg(ret_ty, 1);
                        self.world.tys.adt(outer_adt, &[vec_ty, err_ty])
                    };
                    let (ok_name, err_name) = if is_opt { ("Some", "None") } else { ("Ok", "Err") };
                    if let (Some(ok_v), Some(err_v)) = (
                        self.adt_variant_by_name(outer_adt, ok_name),
                        self.adt_variant_by_name(outer_adt, err_name),
                    ) && let Some(collected) = self.try_lower_iter_fmt_method(collect_def, &[iter], wrapped_vec_ty, expr)?
                    {
                        let col_p = self.spill(collected, wrapped_vec_ty)?;
                        let dest = self.dest(ret_ty)?;
                        let ok_bb = self.b.create_block();
                        let err_bb = self.b.create_block();
                        let join = self.b.create_block();
                        if let Some(is_ok) = self.variant_test(col_p, wrapped_vec_ty, ok_v)? {
                            self.b.brif(is_ok, ok_bb, &[], err_bb, &[]);
                        } else {
                            self.b.jump(ok_bb, &[]);
                        }
                        self.b.switch_to_block(ok_bb);
                        let vp = self.project_field_any(col_p, wrapped_vec_ty, ok_v, 0, expr)?;
                        let vec_addr = self.place_addr(vp, vec_ty, expr)?;
                        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vec_addr, src_ptr as i32);
                        let cap = self.b.load(Type::I64, MemFlags::aligned(8), vec_addr, src_cap as i32);
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), vec_addr, src_len as i32);
                        let dq_lay = self.lay(inner_dq)?;
                        let slot = self.slot(dq_lay.size.max(1), dq_lay.align.max(1))?;
                        let zero = self.b.iconst(Type::I64, 0);
                        self.b.store(MemFlags::aligned(8), zero, slot, head_off as i32);
                        self.b.store(MemFlags::aligned(8), len, slot, len_off as i32);
                        self.b.store(MemFlags::aligned(8), ptr, slot, ptr_off as i32);
                        self.b.store(MemFlags::aligned(8), cap, slot, cap_off as i32);
                        let dq_v = self.canonical_owned(slot, inner_dq)?;
                        let wrapped_ok = self.construct(ret_ty, ok_v, &[dq_v])?;
                        if let Some(d) = dest {
                            self.store(d, wrapped_ok, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(err_bb);
                        let wrapped_err = if is_opt {
                            self.construct(ret_ty, err_v, &[])?
                        } else {
                            let err_ty = self.world.tys.arg(ret_ty, 1);
                            let ep = self.project_field_any(col_p, wrapped_vec_ty, err_v, 0, expr)?;
                            let ev = self.read(ep, err_ty)?;
                            self.construct(ret_ty, err_v, &[ev])?
                        };
                        if let Some(d) = dest {
                            self.store(d, wrapped_err, ret_ty)?;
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
        let Some((head_off, len_off, ptr_off, cap_off, elem_ty)) = self.vec_deque_field_offsets(ret_ty)? else {
            return Ok(None);
        };
        if !self.uses_global_allocator(ret_ty) || self.iter_item_ty(iter.1)? != Some(elem_ty) {
            return Ok(None);
        }
        let (Some(vec_def), Some(global_def)) = (self.world.prelude_def("Vec", true), self.world.path_def("alloc::alloc::Global")) else {
            return Ok(None);
        };
        let global_ty = self.world.tys.adt(global_def, &[]);
        let vec_ty = self.world.tys.adt(vec_def, &[elem_ty, global_ty]);
        let Some((src_ptr, src_cap, src_len, _)) = self.vec_field_offsets(vec_ty)? else {
            return Ok(None);
        };
        let Some(vec) = self.emit_collect_into_vec(iter, elem_ty, vec_ty, expr)? else {
            return Ok(None);
        };
        let vec_place = self.spill(vec, vec_ty)?;
        let vec_addr = self.place_addr(vec_place, vec_ty, expr)?;
        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vec_addr, src_ptr as i32);
        let cap = self.b.load(Type::I64, MemFlags::aligned(8), vec_addr, src_cap as i32);
        let len = self.b.load(Type::I64, MemFlags::aligned(8), vec_addr, src_len as i32);
        let lay = self.lay(ret_ty)?;
        let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
        let zero = self.b.iconst(Type::I64, 0);
        self.b.store(MemFlags::aligned(8), zero, slot, head_off as i32);
        self.b.store(MemFlags::aligned(8), len, slot, len_off as i32);
        self.b.store(MemFlags::aligned(8), ptr, slot, ptr_off as i32);
        self.b.store(MemFlags::aligned(8), cap, slot, cap_off as i32);
        self.canonical_owned(slot, ret_ty).map(Some)
    }

    fn once_with_field(&mut self, ty: Ty) -> R<Option<(u64, Ty, Ty)>> {
        if self.world.tys.kind(ty) != K::Adt || !self.world.path_eq(self.world.tys.a(ty), "core::iter::sources::once_with::OnceWith") {
            return Ok(None);
        }
        let (lay, fields) = self.field_layout(ty, NONE)?;
        let [option] = &*fields else { return Ok(None) };
        if self.world.tys.kind(*option) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(*option)) {
            return Ok(None);
        }
        let [function] = self.world.tys.args_of(*option) else {
            return Ok(None);
        };
        Ok(Some((lay.offsets[0], *option, *function)))
    }

    fn repeat_with_iter_offsets(&mut self, ty: Ty) -> R<Option<(u64, Ty, Ty)>> {
        if self.world.tys.kind(ty) != K::Adt
            || self.world.path_small(self.world.tys.a(ty)) != "core::iter::sources::repeat_with::RepeatWith"
        {
            return Ok(None);
        }
        let Some((off, raw_f_ty)) = self.adt_field_by_name(ty, "repeater")? else {
            return Ok(None);
        };
        let f_ty = self.world.normalize_deep(raw_f_ty);
        let Some(item_ty) = self.callable_ret_ty(f_ty, 0) else {
            return Ok(None);
        };
        Ok(Some((off, f_ty, item_ty)))
    }

    fn emit_repeat_with_next(&mut self, iter_addr: Value, (off, f_ty, item_ty): (u64, Ty, Ty), ret_ty: Ty, some_v: u32, expr: u32) -> R<V> {
        let addr = self.ptr_add(iter_addr, off);
        let callee = match self.world.tys.kind(f_ty) {
            K::Closure => V::Mem(addr),
            K::FnPtr => self.read(Place::Mem(addr, None), f_ty)?,
            _ => V::Zst,
        };
        let item = self.call_callable_val(callee, f_ty, &[], item_ty, expr)?;
        if self.dead() {
            return Ok(V::Zst);
        }
        self.construct(ret_ty, some_v, &[item])
    }

    fn exact_len_ok(&mut self, ty: Ty) -> R<bool> {
        if self.can_emit_iter_len(ty)? {
            return Ok(true);
        }
        if let Some(c) = self.copied_iter_offsets(ty)? {
            return self.exact_len_ok(c.it_ty);
        }
        if let Some(c) = self.cloned_iter_offsets(ty)? {
            return self.exact_len_ok(c.it_ty);
        }
        if let Some(m) = self.map_iter_offsets(ty)? {
            return self.exact_len_ok(m.iter_ty);
        }
        if let Some(sk) = self.skip_iter_offsets(ty)? {
            return self.exact_len_ok(sk.inner_ty);
        }
        if let Some(rv) = self.rev_iter_offsets(ty)? {
            return self.exact_len_ok(rv.inner_ty);
        }
        Ok(false)
    }

    fn emit_exact_len(&mut self, addr: Value, ty: Ty, expr: u32) -> R<Value> {
        if self.can_emit_iter_len(ty)? {
            return self.emit_iter_len(addr, ty, expr);
        }
        if let Some(c) = self.copied_iter_offsets(ty)? {
            let sub = self.ptr_add(addr, c.it_off);
            return self.emit_exact_len(sub, c.it_ty, expr);
        }
        if let Some(c) = self.cloned_iter_offsets(ty)? {
            let sub = self.ptr_add(addr, c.it_off);
            return self.emit_exact_len(sub, c.it_ty, expr);
        }
        if let Some(m) = self.map_iter_offsets(ty)? {
            let sub = self.ptr_add(addr, m.iter_off);
            return self.emit_exact_len(sub, m.iter_ty, expr);
        }
        if let Some(rv) = self.rev_iter_offsets(ty)? {
            let sub = self.ptr_add(addr, rv.iter_off);
            return self.emit_exact_len(sub, rv.inner_ty, expr);
        }
        let Some(sk) = self.skip_iter_offsets(ty)? else {
            unreachable!("exact_len_ok verified");
        };
        let sub = self.ptr_add(addr, sk.iter_off);
        let inner_len = self.emit_exact_len(sub, sk.inner_ty, expr)?;
        let skipped = self.b.load(Type::I64, MemFlags::aligned(8), addr, sk.n_off as i32);
        let more = self.b.icmp(IntCC::Ugt, inner_len, skipped);
        let diff = self.b.binary(BinaryOp::Isub, inner_len, skipped);
        let zero = self.b.iconst(Type::I64, 0);
        Ok(self.b.select(more, diff, zero))
    }

    fn can_emit_skip_enumerate_back(&mut self, ty: Ty) -> R<bool> {
        if let Some(sk) = self.skip_iter_offsets(ty)?
            && self.can_emit_iter_next_back(sk.inner_ty)?
            && self.exact_len_ok(sk.inner_ty)?
        {
            return Ok(true);
        }
        if let Some((_, _, inner_ty)) = self.enumerate_iter_offsets(ty)?
            && !self.can_emit_iter_len(inner_ty)?
            && self.can_emit_iter_next_back(inner_ty)?
            && self.exact_len_ok(inner_ty)?
        {
            return Ok(true);
        }
        Ok(false)
    }

    #[inline(never)]
    fn emit_skip_enumerate_next_back(&mut self, iter_addr: Value, iter_ty: Ty, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let Some(opt_def) = self.world.prelude_def("Option", true) else {
            return Ok(None);
        };
        let (Some(some_v), Some(none_v)) = (self.adt_variant_by_name(opt_def, "Some"), self.adt_variant_by_name(opt_def, "None")) else {
            return Ok(None);
        };
        let dest = self.dest(ret_ty)?;
        let pull = self.b.create_block();
        let empty = self.b.create_block();
        let join = self.b.create_block();
        if let Some(sk) = self.skip_iter_offsets(iter_ty)? {
            let inner_addr = self.ptr_add(iter_addr, sk.iter_off);
            let len = self.emit_exact_len(inner_addr, sk.inner_ty, expr)?;
            let skipped = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, sk.n_off as i32);
            let more = self.b.icmp(IntCC::Ugt, len, skipped);
            self.b.brif(more, pull, &[], empty, &[]);
            self.b.switch_to_block(pull);
            let Some(item) = self.emit_iter_next_back(inner_addr, sk.inner_ty, ret_ty, expr)? else {
                return Ok(None);
            };
            if !self.dead() {
                if let Some(d) = dest {
                    self.store(d, item, ret_ty)?;
                }
                self.b.jump(join, &[]);
            }
        } else if let Some((iter_off, count_off, inner_ty)) = self.enumerate_iter_offsets(iter_ty)? {
            let tuple_ty = self.world.tys.arg(ret_ty, 0);
            let item_ty = self.world.tys.arg(tuple_ty, 1);
            let inner_opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
            let inner_addr = self.ptr_add(iter_addr, iter_off);
            let Some(next) = self.emit_iter_next_back(inner_addr, inner_ty, inner_opt_ty, expr)? else {
                return Ok(None);
            };
            let place = self.spill(next, inner_opt_ty)?;
            let present = self
                .variant_test(place, inner_opt_ty, some_v)?
                .ok_or(Error::Unsupported("Option::Some", expr))?;
            self.b.brif(present, pull, &[], empty, &[]);
            self.b.switch_to_block(pull);
            let field = self.project_field_any(place, inner_opt_ty, some_v, 0, expr)?;
            let item = self.read(field, item_ty)?;
            let remaining = self.emit_exact_len(inner_addr, inner_ty, expr)?;
            let count = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, count_off as i32);
            let index = self.b.binary(BinaryOp::Iadd, count, remaining);
            let pair = self.construct(tuple_ty, NONE, &[V::Scalar(index), item])?;
            let found = self.construct(ret_ty, some_v, &[pair])?;
            if let Some(d) = dest {
                self.store(d, found, ret_ty)?;
            }
            self.b.jump(join, &[]);
        } else {
            return Ok(None);
        }
        self.b.switch_to_block(empty);
        let nothing = self.construct(ret_ty, none_v, &[])?;
        if let Some(d) = dest {
            self.store(d, nothing, ret_ty)?;
        }
        self.b.jump(join, &[]);
        self.b.switch_to_block(join);
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    fn flatten_into_iter_ok(&mut self, src_ty: Ty, dst_ty: Ty) -> R<bool> {
        if src_ty == dst_ty || self.vec_deque_into_iter_ok(src_ty, dst_ty)? {
            return Ok(true);
        }
        Ok(self.trait_into_iter_resolves(src_ty))
    }

    pub(super) fn vec_deque_into_iter_ok(&mut self, src_ty: Ty, dst_ty: Ty) -> R<bool> {
        if !self.world.tys.kind(src_ty).is_ref() {
            return Ok(false);
        }
        let Some((_, _, _, _, item_ty)) = self.vec_deque_iter_offsets(dst_ty)? else {
            return Ok(false);
        };
        let deque_ty = self.world.normalize_deep(self.world.tys.inner(src_ty));
        let Some((_, _, _, _, elem_ty)) = self.vec_deque_field_offsets(deque_ty)? else {
            return Ok(false);
        };
        let is_mut = self.world.tys.kind(src_ty) == K::RefMut;
        Ok(item_ty == self.world.tys.reference(elem_ty, is_mut))
    }

    #[inline(never)]
    fn flatten_inner_iter(&mut self, item: V, src_ty: Ty, dst_ty: Ty) -> R<Option<V>> {
        if !self.vec_deque_into_iter_ok(src_ty, dst_ty)? {
            return self.try_lower_into_iter_val(item, src_ty, dst_ty);
        }
        self.deque_slice_iter((item, src_ty), dst_ty, None)
    }

    pub(super) fn deque_slice_iter(&mut self, (item, src_ty): (V, Ty), dst_ty: Ty, range: Option<((V, Ty), u32)>) -> R<Option<V>> {
        let Some((i1_off, i1_ty, i2_off, i2_ty, _)) = self.vec_deque_iter_offsets(dst_ty)? else {
            return Ok(None);
        };
        let deque_ty = self.world.normalize_deep(self.world.tys.inner(src_ty));
        let Some((head_off, len_off, ptr_off, cap_off, elem_ty)) = self.vec_deque_field_offsets(deque_ty)? else {
            return Ok(None);
        };
        let addr = self.scalar(item, src_ty)?;
        let head = self.b.load(Type::I64, MemFlags::aligned(8), addr, head_off as i32);
        let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
        let cap = self.b.load(Type::I64, MemFlags::aligned(8), addr, cap_off as i32);
        let buf = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
        let elem_size = self.lay(elem_ty)?.size;
        let (head, len) = if let Some((range, expr)) = range {
            let (start, end) = self.checked_range_indices(len, range, expr)?;
            (self.deque_index(head, start, cap), self.b.binary(BinaryOp::Isub, end, start))
        } else {
            (head, len)
        };
        let first_len = if elem_size == 0 {
            len
        } else {
            let room = self.b.binary(BinaryOp::Isub, cap, head);
            let fits = self.b.icmp(IntCC::Ult, len, room);
            self.b.select(fits, len, room)
        };
        let second_len = self.b.binary(BinaryOp::Isub, len, first_len);
        let first_ptr = if elem_size == 0 {
            buf
        } else {
            let size = self.b.iconst(Type::I64, elem_size as u128);
            let byte_off = self.b.binary(BinaryOp::Imul, head, size);
            let byte_off = self.b.cast(CastOp::Bitcast, Type::Ptr, byte_off);
            self.b.binary(BinaryOp::Iadd, buf, byte_off)
        };
        let (Some(first), Some(second)) = (
            self.construct_slice_iter(first_ptr, first_len, i1_ty)?,
            self.construct_slice_iter(buf, second_len, i2_ty)?,
        ) else {
            return Ok(None);
        };
        let lay = self.lay(dst_ty)?;
        let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
        let first_slot = self.ptr_add(slot, i1_off);
        self.store(Place::Mem(first_slot, None), first, i1_ty)?;
        let second_slot = self.ptr_add(slot, i2_off);
        self.store(Place::Mem(second_slot, None), second, i2_ty)?;
        self.canonical_owned(slot, dst_ty).map(Some)
    }

    fn trait_into_iter_resolves(&mut self, src_ty: Ty) -> bool {
        let Some(method) = self.world.lang_def("into_iter").or_else(|| {
            self.world
                .prelude_def("IntoIterator", true)
                .or_else(|| self.world.path_def("core::iter::traits::collect::IntoIterator"))
                .and_then(|t| self.world.trait_method(t, "into_iter"))
        }) else {
            return false;
        };
        let Some((impl_fn, rlist)) = self.world.resolve_trait_call(method, &[src_ty]) else {
            return false;
        };
        let rargs = self.world.tys.tuple(&rlist);
        self.can_call_iter_impl(impl_fn, rargs)
    }

    #[inline(never)]
    fn try_emit_flatten_next_via_trait(
        &mut self,
        iter_addr: Value,
        iter_ty: Ty,
        ret_ty: Ty,
        some_v: u32,
        none_v: u32,
        expr: u32,
    ) -> R<Option<V>> {
        let Some(fl) = self.flatten_iter_offsets(iter_ty)? else {
            return Ok(None);
        };
        let Some(outer_item_ty) = self.iter_item_ty(fl.outer_ty)? else {
            return Ok(None);
        };
        if self.iter_item_ty(fl.inner_ty)?.is_none() || !self.flatten_into_iter_ok(outer_item_ty, fl.inner_ty)? {
            return Ok(None);
        }
        let opt_def = self.world.tys.a(ret_ty);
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
        let Some(fres) = self.emit_iter_next(fu_addr, fl.inner_ty, ret_ty, expr)? else {
            return Err(Error::Unsupported("flatten front iter next", expr));
        };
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
            .ok_or(Error::Unsupported("flatten outer next", expr))?;
        let ores_place = self.spill(ores, outer_opt_ty)?;
        let o_is_some = self
            .variant_test(ores_place, outer_opt_ty, some_v)?
            .ok_or(Error::Unsupported("Option::Some", expr))?;
        self.b.brif(o_is_some, outer_some, &[], outer_none, &[]);

        self.b.switch_to_block(outer_some);
        let oitem_p = self.project_field_any(ores_place, outer_opt_ty, some_v, 0, expr)?;
        let oitem_v = self.read(oitem_p, outer_item_ty)?;
        let new_inner = self
            .flatten_inner_iter(oitem_v, outer_item_ty, fl.inner_ty)?
            .ok_or(Error::Unsupported("flatten into_iter", expr))?;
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
            .ok_or(Error::Unsupported("flatten back next", expr))?;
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
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    pub(super) fn try_lower_iter_fmt_method(&mut self, def: u32, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let name = self.world.name(def).to_string();
        let recv_ty = values[0].1;
        let rk = self.world.tys.kind(recv_ty);
        if name == "extract_if" && rk == K::RefMut {
            return self.start_extract(values, ret_ty, expr);
        }
        if let Some(v) = self.try_lower_regex_stdlib(def, values, ret_ty, expr)? {
            return Ok(Some(v));
        }

        if name == "collect"
            && values.len() == 1
            && let Some(v) = self.try_lower_collect_vec_deque(def, values[0], ret_ty, expr)?
        {
            return Ok(Some(v));
        }
        if name == "extend"
            && values.len() == 2
            && ret_ty == Tys::UNIT
            && let Some(v) = self.try_lower_vec_extend_into_iter(values, expr)?
        {
            return Ok(Some(v));
        }

        if matches!(name.as_str(), "escape_default" | "escape_ascii")
            && values.len() == 1
            && recv_ty == Tys::U8
            && let Some(ed) = self.escape_default_offsets(ret_ty)?
        {
            let b = self.scalar(values[0].0, Tys::U8)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size, lay.align)?;
            let data = self.ptr_add(slot, ed.data_off);
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            let two8 = self.b.iconst(Type::I8, 2);
            let four8 = self.b.iconst(Type::I8, 4);
            let bslash = self.b.iconst(Type::I8, 0x5c);
            self.b.store(MemFlags::aligned(1), zero8, slot, ed.start_off as i32);

            let check_tab = self.b.create_block();
            let check_cr = self.b.create_block();
            let check_nl = self.b.create_block();
            let check_bs = self.b.create_block();
            let check_sq = self.b.create_block();
            let check_dq = self.b.create_block();
            let check_print = self.b.create_block();
            let emit_esc2 = self.b.create_block();
            let emit_raw = self.b.create_block();
            let emit_hex = self.b.create_block();
            let done_bb = self.b.create_block();
            let esc_ch = self.b.declare_var(Type::I8);
            self.b.jump(check_tab, &[]);

            let cases: [(nanorust_ir::Block, nanorust_ir::Block, u8, u8); 6] = [
                (check_tab, check_cr, 0x09, b't'),
                (check_cr, check_nl, 0x0d, b'r'),
                (check_nl, check_bs, 0x0a, b'n'),
                (check_bs, check_sq, 0x5c, 0x5c),
                (check_sq, check_dq, 0x27, 0x27),
                (check_dq, check_print, 0x22, 0x22),
            ];
            for (cur_bb, nxt_bb, match_b, out_b) in cases {
                self.b.switch_to_block(cur_bb);
                let mb = self.b.iconst(Type::I8, match_b as u128);
                let ob = self.b.iconst(Type::I8, out_b as u128);
                self.b.def_var(esc_ch, ob);
                let eq = self.b.icmp(IntCC::Eq, b, mb);
                self.b.brif(eq, emit_esc2, &[], nxt_bb, &[]);
            }

            self.b.switch_to_block(check_print);
            let c20 = self.b.iconst(Type::I8, 0x20);
            let c7e = self.b.iconst(Type::I8, 0x7e);
            let ge20 = self.b.icmp(IntCC::Uge, b, c20);
            let le7e = self.b.icmp(IntCC::Ule, b, c7e);
            let is_print = self.b.binary(BinaryOp::Band, ge20, le7e);
            self.b.brif(is_print, emit_raw, &[], emit_hex, &[]);

            self.b.switch_to_block(emit_esc2);
            self.b.store(MemFlags::aligned(1), bslash, data, 0);
            let ecv = self.b.use_var(esc_ch);
            self.b.store(MemFlags::aligned(1), ecv, data, 1);
            self.b.store(MemFlags::aligned(1), two8, slot, ed.end_off as i32);
            self.b.jump(done_bb, &[]);

            self.b.switch_to_block(emit_raw);
            self.b.store(MemFlags::aligned(1), b, data, 0);
            self.b.store(MemFlags::aligned(1), one8, slot, ed.end_off as i32);
            self.b.jump(done_bb, &[]);

            self.b.switch_to_block(emit_hex);
            let ch_x = self.b.iconst(Type::I8, b'x' as u128);
            let s4 = self.b.iconst(Type::I8, 4);
            let m0f = self.b.iconst(Type::I8, 0x0f);
            let c10 = self.b.iconst(Type::I8, 10);
            let c0 = self.b.iconst(Type::I8, b'0' as u128);
            let ca = self.b.iconst(Type::I8, (b'a' - 10) as u128);
            let hi_n = self.b.binary(BinaryOp::Ushr, b, s4);
            let lo_n = self.b.binary(BinaryOp::Band, b, m0f);
            let hi_lt = self.b.icmp(IntCC::Ult, hi_n, c10);
            let hi_d = self.b.binary(BinaryOp::Iadd, hi_n, c0);
            let hi_a = self.b.binary(BinaryOp::Iadd, hi_n, ca);
            let hi_c = self.b.select(hi_lt, hi_d, hi_a);
            let lo_lt = self.b.icmp(IntCC::Ult, lo_n, c10);
            let lo_d = self.b.binary(BinaryOp::Iadd, lo_n, c0);
            let lo_a = self.b.binary(BinaryOp::Iadd, lo_n, ca);
            let lo_c = self.b.select(lo_lt, lo_d, lo_a);
            self.b.store(MemFlags::aligned(1), bslash, data, 0);
            self.b.store(MemFlags::aligned(1), ch_x, data, 1);
            self.b.store(MemFlags::aligned(1), hi_c, data, 2);
            self.b.store(MemFlags::aligned(1), lo_c, data, 3);
            self.b.store(MemFlags::aligned(1), four8, slot, ed.end_off as i32);
            self.b.jump(done_bb, &[]);

            self.b.switch_to_block(done_bb);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if let Some(v) = self.try_lower_path_error_leaf(def, values, ret_ty)? {
            return Ok(Some(v));
        }

        if name == "fuse"
            && values.len() == 1
            && let Some(v) = self.try_lower_iter_fuse(values[0], ret_ty)?
        {
            return Ok(Some(v));
        }
        if name == "find"
            && values.len() == 2
            && rk == K::RefMut
            && let Some(v) = self.try_lower_iter_find(values, ret_ty, expr)?
        {
            return Ok(Some(v));
        }
        if (name == "map_err" || name == "map")
            && values.len() == 2
            && let Some(v) = self.try_lower_result_map_by_ref(name == "map_err", values, ret_ty, expr)?
        {
            return Ok(Some(v));
        }

        if name == "find_map"
            && values.len() == 2
            && rk == K::RefMut
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
            && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
        {
            let iter_ty = self.world.tys.inner(recv_ty);
            if let Some(item_ty) = self.iter_item_ty(iter_ty)? {
                let iter_addr = self.scalar(values[0].0, recv_ty)?;
                let f_ty = values[1].1;
                let f_place = self.spill(values[1].0, f_ty)?;
                let f_addr = self.place_addr(f_place, f_ty, expr)?;
                let opt_item_ty = self.world.tys.adt(opt_def, &[item_ty]);
                let dest = self.dest(ret_ty)?;
                let hdr = self.b.create_block();
                let call_bb = self.b.create_block();
                let hit_bb = self.b.create_block();
                let none_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(hdr);
                if let Some(next_opt) = self.emit_iter_next(iter_addr, iter_ty, opt_item_ty, expr)?
                    && !self.dead()
                {
                    let np = self.spill(next_opt, opt_item_ty)?;
                    if let Some(is_some) = self.variant_test(np, opt_item_ty, some_v)? {
                        self.b.brif(is_some, call_bb, &[], none_bb, &[]);
                        self.b.switch_to_block(call_bb);
                        let ip = self.project_field_any(np, opt_item_ty, some_v, 0, expr)?;
                        let iv = self.read(ip, item_ty)?;
                        let mapped = self.call_iter_fn(f_addr, f_ty, &[(iv, item_ty)], ret_ty, expr)?;
                        if !self.dead() {
                            let mp = self.spill(mapped, ret_ty)?;
                            if let Some(m_some) = self.variant_test(mp, ret_ty, some_v)? {
                                self.b.brif(m_some, hit_bb, &[], hdr, &[]);
                                self.b.switch_to_block(hit_bb);
                                let mv = self.read(mp, ret_ty)?;
                                if let Some(d) = dest {
                                    self.store(d, mv, ret_ty)?;
                                }
                                self.b.jump(join, &[]);
                            }
                        }
                        self.b.switch_to_block(none_bb);
                        let nv = self.construct(ret_ty, none_v, &[])?;
                        if let Some(d) = dest {
                            self.store(d, nv, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(join);
                        if self.needs_drop(f_ty)? {
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(f_addr, f_ty, pad)?;
                        }
                        return match dest {
                            Some(d) => self.read(d, ret_ty).map(Some),
                            None => Ok(Some(V::Zst)),
                        };
                    }
                }
            }
        }

        if matches!(name.as_str(), "as_ref" | "as_mut")
            && values.len() == 1
            && rk.is_ref()
            && rk == self.world.tys.kind(ret_ty)
            && let array = self.world.tys.inner(recv_ty)
            && self.world.tys.kind(array) == K::Array
            && let slice = self.world.tys.inner(ret_ty)
            && self.world.tys.kind(slice) == K::Slice
            && self.world.tys.inner(array) == self.world.tys.inner(slice)
        {
            let ptr = self.scalar(values[0].0, recv_ty)?;
            let len = self.b.iconst(Type::I64, self.world.tys.b(array) as u128);
            return Ok(Some(V::Pair(ptr, len)));
        }
        if name == "entries" && values.len() == 2 && rk == K::RefMut && ret_ty == recv_ty {
            return self.debug_entries(values[0], values[1], expr);
        }

        if name == "cycle"
            && values.len() == 1
            && let Some(c) = self.cycle_iter_offsets(ret_ty)?
            && recv_ty == c.iter_ty
        {
            let source = self.spill(values[0].0, recv_ty)?;
            let addr = self.place_addr(source, recv_ty, expr)?;
            let original = self.clone_cycle_source(addr, recv_ty, expr)?;
            if self.dead() {
                return Ok(Some(V::Zst));
            }
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let orig_addr = self.ptr_add(slot, c.orig_off);
            let iter_addr = self.ptr_add(slot, c.iter_off);
            self.store(Place::Mem(orig_addr, None), original, recv_ty)?;
            self.store(Place::Mem(iter_addr, None), values[0].0, recv_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if values.len() == 1 && rk.is_ref() && self.empty_iter_item(self.world.tys.inner(recv_ty)).is_some() {
            if name == "len" && ret_ty == Tys::USIZE {
                return Ok(Some(V::Scalar(self.b.iconst(Type::I64, 0))));
            }
            if name == "size_hint"
                && self.world.tys.kind(ret_ty) == K::Tuple
                && self.world.tys.args_of(ret_ty).len() == 2
                && let Some(opt_def) = self.world.prelude_def("Option", true)
                && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
            {
                let zero = V::Scalar(self.b.iconst(Type::I64, 0));
                let upper = self.construct(self.world.tys.arg(ret_ty, 1), some_v, &[zero])?;
                return self.construct(ret_ty, NONE, &[zero, upper]).map(Some);
            }
        }
        if matches!(name.as_str(), "fold" | "rfold")
            && values.len() == 3
            && (name == "fold" || self.can_emit_iter_next_back(recv_ty)?)
            && let Some(item_ty) = self.iter_item_ty(recv_ty)?
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
        {
            let opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
            let recv_lay = self.lay(recv_ty)?;
            let iter_addr = if recv_lay.size == 0 {
                self.slot(1, 1)?
            } else {
                let p = self.spill(values[0].0, recv_ty)?;
                self.place_addr(p, recv_ty, expr)?
            };
            let acc_ty = ret_ty;
            let acc_lay = self.lay(acc_ty)?;
            let acc_slot = self.slot(acc_lay.size.max(1), acc_lay.align.max(1))?;
            self.store(Place::Mem(acc_slot, None), values[1].0, acc_ty)?;
            let f_ty = values[2].1;
            let f_lay = self.lay(f_ty)?;
            let f_val = if f_lay.size == 0 {
                values[2].0
            } else {
                let f_slot = self.slot(f_lay.size, f_lay.align)?;
                self.store(Place::Mem(f_slot, None), values[2].0, f_ty)?;
                V::Mem(f_slot)
            };
            let hdr = self.b.create_block();
            self.b.jump(hdr, &[]);
            self.b.switch_to_block(hdr);
            let next = if name == "rfold" {
                self.emit_iter_next_back(iter_addr, recv_ty, opt_ty, expr)?
            } else {
                self.emit_iter_next(iter_addr, recv_ty, opt_ty, expr)?
            };
            if let Some(nv) = next {
                let body = self.b.create_block();
                let done = self.b.create_block();
                if !self.dead() {
                    let np = self.spill(nv, opt_ty)?;
                    let is_some = self
                        .variant_test(np, opt_ty, some_v)?
                        .ok_or(Error::Unsupported("Option::Some", expr))?;
                    self.b.brif(is_some, body, &[], done, &[]);
                    self.b.switch_to_block(body);
                    let pay_p = self.project_field_any(np, opt_ty, some_v, 0, expr)?;
                    let item_v = self.read(pay_p, item_ty)?;
                    let acc_v = self.read(Place::Mem(acc_slot, None), acc_ty)?;
                    let next_acc =
                        self.call_callable_val_with_pad(f_val, f_ty, &[(acc_v, acc_ty), (item_v, item_ty)], acc_ty, None, expr)?;
                    if !self.dead() {
                        self.store(Place::Mem(acc_slot, None), next_acc, acc_ty)?;
                        self.b.jump(hdr, &[]);
                    }
                } else {
                    self.b.switch_to_block(body);
                    self.b.jump(done, &[]);
                }
                self.b.switch_to_block(done);
                return self.read(Place::Mem(acc_slot, None), acc_ty).map(Some);
            }
        }

        if name == "reduce"
            && values.len() == 2
            && let Some(item_ty) = self.iter_item_ty(recv_ty)?
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
            && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.tys.a(ret_ty) == opt_def
            && self.world.tys.args_of(ret_ty).len() == 1
            && self.world.tys.arg(ret_ty, 0) == item_ty
        {
            let opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
            let recv_lay = self.lay(recv_ty)?;
            let iter_addr = if recv_lay.size == 0 {
                self.slot(1, 1)?
            } else {
                let p = self.spill(values[0].0, recv_ty)?;
                self.place_addr(p, recv_ty, expr)?
            };
            let f_ty = values[1].1;
            let f_lay = self.lay(f_ty)?;
            let f_val = if f_lay.size == 0 {
                values[1].0
            } else {
                let f_slot = self.slot(f_lay.size, f_lay.align)?;
                self.store(Place::Mem(f_slot, None), values[1].0, f_ty)?;
                V::Mem(f_slot)
            };
            let acc_lay = self.lay(item_ty)?;
            let acc_slot = self.slot(acc_lay.size.max(1), acc_lay.align.max(1))?;
            let dest = self.dest(ret_ty)?;
            if let Some(first_nv) = self.emit_iter_next(iter_addr, recv_ty, opt_ty, expr)? {
                let first_some_bb = self.b.create_block();
                let empty_bb = self.b.create_block();
                let join = self.b.create_block();
                if !self.dead() {
                    let fp = self.spill(first_nv, opt_ty)?;
                    let is_some = self
                        .variant_test(fp, opt_ty, some_v)?
                        .ok_or(Error::Unsupported("Option::Some", expr))?;
                    self.b.brif(is_some, first_some_bb, &[], empty_bb, &[]);
                    self.b.switch_to_block(first_some_bb);
                    let pay_p = self.project_field_any(fp, opt_ty, some_v, 0, expr)?;
                    let first_item = self.read(pay_p, item_ty)?;
                    self.store(Place::Mem(acc_slot, None), first_item, item_ty)?;
                    let hdr = self.b.create_block();
                    let body = self.b.create_block();
                    let done_fold = self.b.create_block();
                    self.b.jump(hdr, &[]);
                    self.b.switch_to_block(hdr);
                    if let Some(nv) = self.emit_iter_next(iter_addr, recv_ty, opt_ty, expr)?
                        && !self.dead()
                    {
                        let np = self.spill(nv, opt_ty)?;
                        let is_some2 = self
                            .variant_test(np, opt_ty, some_v)?
                            .ok_or(Error::Unsupported("Option::Some", expr))?;
                        self.b.brif(is_some2, body, &[], done_fold, &[]);
                        self.b.switch_to_block(body);
                        let pay_p2 = self.project_field_any(np, opt_ty, some_v, 0, expr)?;
                        let item_v = self.read(pay_p2, item_ty)?;
                        let acc_v = self.read(Place::Mem(acc_slot, None), item_ty)?;
                        let next_acc =
                            self.call_callable_val_with_pad(f_val, f_ty, &[(acc_v, item_ty), (item_v, item_ty)], item_ty, None, expr)?;
                        if !self.dead() {
                            self.store(Place::Mem(acc_slot, None), next_acc, item_ty)?;
                            self.b.jump(hdr, &[]);
                        }
                    }
                    self.b.switch_to_block(done_fold);
                    let final_acc = self.read(Place::Mem(acc_slot, None), item_ty)?;
                    let some_result = self.construct(ret_ty, some_v, &[final_acc])?;
                    if let Some(d) = dest {
                        self.store(d, some_result, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(empty_bb);
                    let none_result = self.construct(ret_ty, none_v, &[])?;
                    if let Some(d) = dest {
                        self.store(d, none_result, ret_ty)?;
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

        if name == "for_each"
            && values.len() == 2
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
        {
            let item_opt = match self.iter_item_ty(recv_ty)? {
                Some(t) => Some(t),
                None => self
                    .world
                    .ext
                    .lang
                    .get("iterator")
                    .copied()
                    .and_then(|ih| self.world.normalize(ih, recv_ty, "Item"))
                    .map(|t| self.world.normalize_deep(t)),
            };
            if let Some(item_ty) = item_opt
                && !self.world.tys.has_param(item_ty)
            {
                let opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
                let recv_lay = self.lay(recv_ty)?;
                let iter_addr = if recv_lay.size == 0 {
                    self.slot(1, 1)?
                } else {
                    let p = self.spill(values[0].0, recv_ty)?;
                    self.place_addr(p, recv_ty, expr)?
                };
                let f_ty = values[1].1;
                let f_lay = self.lay(f_ty)?;
                let f_val = if f_lay.size == 0 {
                    values[1].0
                } else {
                    let f_slot = self.slot(f_lay.size, f_lay.align)?;
                    self.store(Place::Mem(f_slot, None), values[1].0, f_ty)?;
                    V::Mem(f_slot)
                };
                let hdr = self.b.create_block();
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(hdr);
                let next_val = if let Some(nv) = self.emit_iter_next(iter_addr, recv_ty, opt_ty, expr)? {
                    Some(nv)
                } else if let Some(it_trait) = self.world.lang_def("iterator")
                    && let Some(next_fn) = self.world.trait_method(it_trait, "next")
                {
                    let nargs = self.world.tys.tuple(&[recv_ty]);
                    let nabi = self.abi_for(next_fn, nargs, expr)?;
                    let rmut = self.world.tys.reference(recv_ty, true);
                    Some(self.call_args(&nabi, &[(V::Scalar(iter_addr), rmut)], opt_ty)?)
                } else {
                    None
                };
                if let Some(nv) = next_val {
                    let body = self.b.create_block();
                    let done = self.b.create_block();
                    if !self.dead() {
                        let np = self.spill(nv, opt_ty)?;
                        let is_some = self
                            .variant_test(np, opt_ty, some_v)?
                            .ok_or(Error::Unsupported("Option::Some", expr))?;
                        self.b.brif(is_some, body, &[], done, &[]);
                        self.b.switch_to_block(body);
                        let pay_p = self.project_field_any(np, opt_ty, some_v, 0, expr)?;
                        let item_v = self.read(pay_p, item_ty)?;
                        let _ = self.call_callable_val_with_pad(f_val, f_ty, &[(item_v, item_ty)], Tys::UNIT, None, expr)?;
                        if !self.dead() {
                            self.b.jump(hdr, &[]);
                        }
                    } else {
                        self.b.switch_to_block(body);
                        self.b.jump(done, &[]);
                    }
                    self.b.switch_to_block(done);
                    return Ok(Some(V::Zst));
                }
            }
        }

        if matches!(name.as_str(), "map" | "inspect")
            && values.len() == 2
            && let Some(m) = if name == "map" {
                self.map_iter_offsets(ret_ty)?
            } else {
                self.inspect_iter_offsets(ret_ty)?
            }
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

        if matches!(name.as_str(), "scan" | "map_while")
            && let Some(mw) = self.option_map_offsets(ret_ty)?
            && (name == "scan") == mw.state.is_some()
            && values.len() == 2 + usize::from(mw.state.is_some())
            && values[0].1 == mw.iter_ty
            && mw.state.is_none_or(|(_, ty)| values[1].1 == ty)
            && values[values.len() - 1].1 == mw.f_ty
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let iter_addr = self.ptr_add(slot, mw.iter_off);
            let f_addr = self.ptr_add(slot, mw.f_off);
            self.store(Place::Mem(iter_addr, None), values[0].0, mw.iter_ty)?;
            if let Some((off, ty)) = mw.state {
                let state_addr = self.ptr_add(slot, off);
                self.store(Place::Mem(state_addr, None), values[1].0, ty)?;
            }
            self.store(Place::Mem(f_addr, None), values[values.len() - 1].0, mw.f_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "chunk_by"
            && values.len() == 2
            && let Some(chunk) = self.chunk_by_offsets(ret_ty)?
            && values[0].1 == chunk.slice_ty
            && values[1].1 == chunk.pred_ty
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let slice = self.ptr_add(slot, chunk.slice_off);
            let pred = self.ptr_add(slot, chunk.pred_off);
            self.store(Place::Mem(slice, None), values[0].0, chunk.slice_ty)?;
            self.store(Place::Mem(pred, None), values[1].0, chunk.pred_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if matches!(name.as_str(), "split" | "split_inclusive" | "rsplit")
            && values.len() == 2
            && let Some((v_off, v_ty, pred_off, pred_ty, fin_off, inclusive)) = self.slice_split_iter_offsets(ret_ty)?
            && values[0].1 == v_ty
            && values[1].1 == pred_ty
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let va = self.ptr_add(slot, v_off);
            let pa = self.ptr_add(slot, pred_off);
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            self.store(Place::Mem(va, None), values[0].0, v_ty)?;
            self.store(Place::Mem(pa, None), values[1].0, pred_ty)?;
            let fin_init = if inclusive {
                let (_, slen) = self.pair(values[0].0, v_ty)?;
                let zero64 = self.b.iconst(Type::I64, 0);
                let is_empty = self.b.icmp(IntCC::Eq, slen, zero64);
                self.b.select(is_empty, one8, zero8)
            } else {
                zero8
            };
            self.b.store(MemFlags::aligned(1), fin_init, slot, fin_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if matches!(name.as_str(), "skip_while" | "take_while")
            && values.len() == 2
            && let Some((iter_off, iter_ty, flag_off, pred_off, pred_ty)) = self.while_iter_offsets(ret_ty)?
            && values[0].1 == iter_ty
            && values[1].1 == pred_ty
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let ia = self.ptr_add(slot, iter_off);
            let pa = self.ptr_add(slot, pred_off);
            let zero8 = self.b.iconst(Type::I8, 0);
            self.store(Place::Mem(ia, None), values[0].0, iter_ty)?;
            self.store(Place::Mem(pa, None), values[1].0, pred_ty)?;
            self.b.store(MemFlags::aligned(1), zero8, slot, flag_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if name == "split_ascii_whitespace"
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && let Some((v_off, fin_off)) = self.str_split_ascii_ws_offsets(ret_ty)?
        {
            let (sptr, slen) = self.pair(values[0].0, recv_ty)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let zero8 = self.b.iconst(Type::I8, 0);
            let sz_v = self.b.iconst(Type::I64, lay.size.max(1) as u128);
            self.b.memset(slot, zero8, sz_v);
            let va = self.ptr_add(slot, v_off);
            self.b.store(MemFlags::aligned(8), sptr, va, 0);
            self.b.store(MemFlags::aligned(8), slen, va, 8);
            self.b.store(MemFlags::aligned(1), zero8, slot, fin_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if name == "encode_utf16"
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "core::str::iter::EncodeUtf16"
            && let Some((ch_off, ch_ty)) = self.field_offset_by_name(ret_ty, "chars")?
            && let Some((ex_off, _)) = self.field_offset_by_name(ret_ty, "extra")?
            && let Some(ch_offs) = self.chars_iter_offsets(ch_ty)?
        {
            let (sptr, slen) = self.pair(values[0].0, recv_ty)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let slen_p = self.b.cast(CastOp::Bitcast, Type::Ptr, slen);
            let end_p = self.b.binary(BinaryOp::Iadd, sptr, slen_p);
            let zero16 = self.b.iconst(Type::I16, 0);
            self.b.store(MemFlags::aligned(8), sptr, slot, (ch_off + ch_offs.ptr_off) as i32);
            self.b.store(MemFlags::aligned(8), end_p, slot, (ch_off + ch_offs.end_off) as i32);
            self.b.store(MemFlags::aligned(2), zero16, slot, ex_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if name == "encode_utf16"
            && values.len() == 2
            && recv_ty == Tys::CHAR
            && self.world.tys.kind(values[1].1) == K::RefMut
            && self.world.tys.kind(self.world.tys.inner(values[1].1)) == K::Slice
            && self.world.tys.inner(self.world.tys.inner(values[1].1)) == Ty(K::U16 as u32)
            && self.world.tys.kind(ret_ty) == K::RefMut
        {
            let ch = self.scalar(values[0].0, Tys::CHAR)?;
            let (bptr, _blen) = self.pair(values[1].0, values[1].1)?;
            let c10000 = self.b.iconst(Type::I32, 0x10000);
            let is_bmp = self.b.icmp(IntCC::Ult, ch, c10000);
            let len_var = self.b.declare_var(Type::I64);
            let bmp_bb = self.b.create_block();
            let sur_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(is_bmp, bmp_bb, &[], sur_bb, &[]);
            self.b.switch_to_block(bmp_bb);
            let u0 = self.b.cast(CastOp::Trunc, Type::I16, ch);
            self.b.store(MemFlags::aligned(2), u0, bptr, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            self.b.def_var(len_var, one64);
            self.b.jump(join, &[]);
            self.b.switch_to_block(sur_bb);
            let adj = self.b.binary(BinaryOp::Isub, ch, c10000);
            let s10 = self.b.iconst(Type::I32, 10);
            let m3ff = self.b.iconst(Type::I32, 0x3ff);
            let d800 = self.b.iconst(Type::I32, 0xd800);
            let dc00 = self.b.iconst(Type::I32, 0xdc00);
            let hi_sh = self.b.binary(BinaryOp::Ushr, adj, s10);
            let hi32 = self.b.binary(BinaryOp::Bor, hi_sh, d800);
            let lo_m = self.b.binary(BinaryOp::Band, adj, m3ff);
            let lo32 = self.b.binary(BinaryOp::Bor, lo_m, dc00);
            let hi16 = self.b.cast(CastOp::Trunc, Type::I16, hi32);
            let lo16 = self.b.cast(CastOp::Trunc, Type::I16, lo32);
            self.b.store(MemFlags::aligned(2), hi16, bptr, 0);
            self.b.store(MemFlags::aligned(2), lo16, bptr, 2);
            let two64 = self.b.iconst(Type::I64, 2);
            self.b.def_var(len_var, two64);
            self.b.jump(join, &[]);
            self.b.switch_to_block(join);
            return Ok(Some(V::Pair(bptr, self.b.use_var(len_var))));
        }

        if name == "decode_utf16"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "core::char::decode::DecodeUtf16"
            && let Some((in_off, in_ty)) = self.field_offset_by_name(ret_ty, "iter")?
            && let Some((buf_off, buf_ty)) = self.field_offset_by_name(ret_ty, "buf")?
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
            && let Some(iter_val) = self.try_lower_into_iter_val(values[0].0, values[0].1, in_ty)?
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let ia = self.ptr_add(slot, in_off);
            let ba = self.ptr_add(slot, buf_off);
            self.store(Place::Mem(ia, None), iter_val, in_ty)?;
            let nv = self.construct(buf_ty, none_v, &[])?;
            self.store(Place::Mem(ba, None), nv, buf_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if name == "unpaired_surrogate"
            && values.len() == 1
            && rk.is_ref()
            && ret_ty == Ty(K::U16 as u32)
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "core::char::decode::DecodeUtf16Error"
        {
            let p = self.scalar(values[0].0, recv_ty)?;
            return Ok(Some(V::Scalar(self.b.load(Type::I16, MemFlags::aligned(2), p, 0))));
        }

        if name == "write_char"
            && values.len() == 2
            && rk == K::RefMut
            && values[1].1 == Tys::CHAR
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
        {
            let w_inner = self.world.tys.inner(recv_ty);
            if self.world.tys.kind(w_inner) == K::RefMut && matches!(self.lay(w_inner)?.repr, Repr::Scalar(_)) {
                let addr = self.scalar(values[0].0, recv_ty)?;
                let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
                return self.try_lower_iter_fmt_method(def, &[(V::Scalar(inner_ptr), w_inner), values[1]], ret_ty, expr);
            }
            let ch = self.scalar(values[1].0, Tys::CHAR)?;
            let buf = self.slot(4, 1)?;
            let clen = self.emit_encode_utf8_char(ch, buf);
            let str_ref_ty = self.world.tys.reference(Tys::STR, false);
            if self.world.tys.kind(w_inner) == K::Adt
                && self.world.prelude_def("String", true) == Some(self.world.tys.a(w_inner))
                && let Some((ptr_off, cap_off, len_off, _)) = self.vec_field_offsets(w_inner)?
                && let Some(ok_v) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "Ok")
            {
                let saddr = self.scalar(values[0].0, recv_ty)?;
                self.emit_vec_extend_bytes(saddr, ptr_off, cap_off, len_off, buf, clen)?;
                return self.construct(ret_ty, ok_v, &[V::Zst]).map(Some);
            }
            if let Some(fmt_write_trait) = self.world.path_def("core::fmt::Write")
                && let Some(ws_method) = self.world.trait_method(fmt_write_trait, "write_str")
            {
                if self.world.tys.kind(w_inner) == K::Adt
                    && self.world.path_small(self.world.tys.a(w_inner)) == "core::fmt::Formatter"
                    && let Some(&(ws_def, _)) = self.world.ext_methods(w_inner, "write_str", true).first()
                {
                    let ws_args = if let Some(kinds) = self.world.param_kinds(ws_def) {
                        let mut a = Vec::with_capacity(kinds.len());
                        for k in kinds {
                            if k == nanorust_export::schema::PARAM_LIFETIME {
                                a.push(Tys::REGION);
                            }
                        }
                        if a.is_empty() { Tys::UNIT } else { self.world.tys.tuple(&a) }
                    } else {
                        Tys::UNIT
                    };
                    let wabi = self.abi_for(ws_def, ws_args, expr)?;
                    return self
                        .call_args(&wabi, &[values[0], (V::Pair(buf, clen), str_ref_ty)], ret_ty)
                        .map(Some);
                }
                if let Some((impl_fn, rlist)) = self.world.resolve_trait_call(ws_method, &[w_inner]) {
                    let rargs = self.world.tys.tuple(&rlist);
                    if !self.world.ext.def_src.contains_key(&impl_fn) || self.world.ext_mono(impl_fn, rargs).is_some() {
                        let wabi = self.abi_for(impl_fn, rargs, expr)?;
                        return self
                            .call_args(&wabi, &[values[0], (V::Pair(buf, clen), str_ref_ty)], ret_ty)
                            .map(Some);
                    }
                }
            }
        }

        if name == "filter"
            && values.len() == 2
            && let Some(f) = self.filter_iter_offsets(ret_ty)?
            && values[0].1 == f.iter_ty
            && values[1].1 == f.pred_ty
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let iter_addr = self.ptr_add(slot, f.iter_off);
            let pred_addr = self.ptr_add(slot, f.pred_off);
            self.store(Place::Mem(iter_addr, None), values[0].0, f.iter_ty)?;
            self.store(Place::Mem(pred_addr, None), values[1].0, f.pred_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if name == "take"
            && values.len() == 2
            && values[1].1 == Tys::USIZE
            && let Some(t) = self.take_iter_offsets(ret_ty)?
            && values[0].1 == t.iter_ty
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let iter_addr = self.ptr_add(slot, t.iter_off);
            let n_val = self.scalar(values[1].0, Tys::USIZE)?;
            self.store(Place::Mem(iter_addr, None), values[0].0, t.iter_ty)?;
            self.b.store(MemFlags::aligned(8), n_val, slot, t.n_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if name == "copied"
            && values.len() == 1
            && let Some(c) = self.copied_iter_offsets(ret_ty)?
            && values[0].1 == c.it_ty
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let it_addr = self.ptr_add(slot, c.it_off);
            self.store(Place::Mem(it_addr, None), values[0].0, c.it_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if name == "cloned"
            && values.len() == 1
            && let Some(c) = self.cloned_iter_offsets(ret_ty)?
            && values[0].1 == c.it_ty
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let it_addr = self.ptr_add(slot, c.it_off);
            self.store(Place::Mem(it_addr, None), values[0].0, c.it_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if name == "bytes"
            && values.len() == 1
            && self.is_read_bytes(ret_ty)
            && let Some((offset, inner)) = self.field_offset_by_name(ret_ty, "inner")?
            && inner == recv_ty
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let field = self.ptr_add(slot, offset);
            self.store(Place::Mem(field, None), values[0].0, inner)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if name == "bytes"
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && let Some(b) = self.str_bytes_iter_offsets(ret_ty)?
            && let Some(c) = self.copied_iter_offsets(b.inner_ty)?
            && let Some((ptr_off, end_off, _, _)) = self.slice_iter_offsets(c.it_ty)?
        {
            let (sptr, slen) = self.pair(values[0].0, recv_ty)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let si_addr = self.ptr_add(slot, b.inner_off + c.it_off);
            let slen_p = self.b.cast(CastOp::Bitcast, Type::Ptr, slen);
            let send = self.b.binary(BinaryOp::Iadd, sptr, slen_p);
            self.b.store(MemFlags::aligned(8), sptr, si_addr, ptr_off as i32);
            self.b.store(MemFlags::aligned(8), send, si_addr, end_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if name == "split_whitespace"
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && let Some(ws) = self.str_split_whitespace_iter_offsets(ret_ty)?
        {
            let (sptr, slen) = self.pair(values[0].0, recv_ty)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            let zero64 = self.b.iconst(Type::I64, 0);
            let sz_v = self.b.iconst(Type::I64, lay.size.max(1) as u128);
            self.b.memset(slot, zero8, sz_v);
            self.b.store(MemFlags::aligned(8), zero64, slot, ws.start_off as i32);
            self.b.store(MemFlags::aligned(8), slen, slot, ws.end_off as i32);
            self.b.store(MemFlags::aligned(1), one8, slot, ws.allow_trailing_off as i32);
            self.b.store(MemFlags::aligned(1), zero8, slot, ws.finished_off as i32);
            let hs_addr = self.ptr_add(slot, ws.haystack_off);
            self.b.store(MemFlags::aligned(8), sptr, hs_addr, 0);
            self.b.store(MemFlags::aligned(8), slen, hs_addr, 8);
            self.b.store(MemFlags::aligned(8), zero64, slot, ws.front_off as i32);
            self.b.store(MemFlags::aligned(8), sptr, slot, ws.chars_ptr_off as i32);
            let slen_p = self.b.cast(CastOp::Bitcast, Type::Ptr, slen);
            let end_ptr = self.b.binary(BinaryOp::Iadd, sptr, slen_p);
            self.b.store(MemFlags::aligned(8), end_ptr, slot, ws.chars_end_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if name == "lines"
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && let Some(sp) = self.str_lines_iter_offsets(ret_ty)?
        {
            let (sptr, slen) = self.pair(values[0].0, recv_ty)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            let zero64 = self.b.iconst(Type::I64, 0);
            let sz_v = self.b.iconst(Type::I64, lay.size.max(1) as u128);
            self.b.memset(slot, zero8, sz_v);
            self.b.store(MemFlags::aligned(8), zero64, slot, sp.start_off as i32);
            self.b.store(MemFlags::aligned(8), slen, slot, sp.end_off as i32);
            self.b.store(MemFlags::aligned(1), zero8, slot, sp.allow_trailing_off as i32);
            let is_empty = self.b.icmp(IntCC::Eq, slen, zero64);
            let fin0 = self.b.select(is_empty, one8, zero8);
            self.b.store(MemFlags::aligned(1), fin0, slot, sp.finished_off as i32);
            let hs_addr = self.ptr_add(slot, sp.haystack_off);
            self.b.store(MemFlags::aligned(8), sptr, hs_addr, 0);
            self.b.store(MemFlags::aligned(8), slen, hs_addr, 8);
            self.b.store(MemFlags::aligned(8), zero64, slot, sp.finger_off as i32);
            self.b.store(MemFlags::aligned(8), slen, slot, sp.finger_back_off as i32);
            let nl32 = self.b.iconst(Type::I32, b'\n' as u128);
            self.b.store(MemFlags::aligned(4), nl32, slot, sp.needle_off as i32);
            self.b.store(MemFlags::aligned(1), one8, slot, sp.utf8_size_off as i32);
            let nl8 = self.b.iconst(Type::I8, b'\n' as u128);
            self.b.store(MemFlags::aligned(1), nl8, slot, sp.utf8_encoded_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if name == "split"
            && values.len() == 2
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && values[1].1 == Tys::CHAR
            && let Some(sp) = self.str_split_char_iter_offsets(ret_ty)?
        {
            let (sptr, slen) = self.pair(values[0].0, recv_ty)?;
            let ch = self.scalar(values[1].0, Tys::CHAR)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            let zero64 = self.b.iconst(Type::I64, 0);
            let sz_v = self.b.iconst(Type::I64, lay.size.max(1) as u128);
            self.b.memset(slot, zero8, sz_v);
            self.b.store(MemFlags::aligned(8), zero64, slot, sp.start_off as i32);
            self.b.store(MemFlags::aligned(8), slen, slot, sp.end_off as i32);
            self.b.store(MemFlags::aligned(1), one8, slot, sp.allow_trailing_off as i32);
            self.b.store(MemFlags::aligned(1), zero8, slot, sp.finished_off as i32);
            let hs_addr = self.ptr_add(slot, sp.haystack_off);
            self.b.store(MemFlags::aligned(8), sptr, hs_addr, 0);
            self.b.store(MemFlags::aligned(8), slen, hs_addr, 8);
            self.b.store(MemFlags::aligned(8), zero64, slot, sp.finger_off as i32);
            self.b.store(MemFlags::aligned(8), slen, slot, sp.finger_back_off as i32);
            self.b.store(MemFlags::aligned(4), ch, slot, sp.needle_off as i32);

            let enc_addr = self.ptr_add(slot, sp.utf8_encoded_off);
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
            let enc_done = self.b.create_block();
            self.b.brif(lt1, b1_bb, &[], c2_bb, &[]);

            self.b.switch_to_block(b1_bb);
            let b0 = self.b.cast(CastOp::Trunc, Type::I8, ch);
            self.b.store(MemFlags::aligned(1), b0, enc_addr, 0);
            self.b.store(MemFlags::aligned(1), one8, slot, sp.utf8_size_off as i32);
            self.b.jump(enc_done, &[]);

            self.b.switch_to_block(c2_bb);
            self.b.brif(lt2, b2_bb, &[], c3_bb, &[]);

            self.b.switch_to_block(b2_bb);
            let s6 = self.b.iconst(Type::I32, 6);
            let m3f = self.b.iconst(Type::I32, 0x3f);
            let p_c0 = self.b.iconst(Type::I32, 0xc0);
            let p_80 = self.b.iconst(Type::I32, 0x80);
            let t0s = self.b.binary(BinaryOp::Ushr, ch, s6);
            let t0 = self.b.binary(BinaryOp::Bor, t0s, p_c0);
            let t1m = self.b.binary(BinaryOp::Band, ch, m3f);
            let t1 = self.b.binary(BinaryOp::Bor, t1m, p_80);
            let t0b = self.b.cast(CastOp::Trunc, Type::I8, t0);
            let t1b = self.b.cast(CastOp::Trunc, Type::I8, t1);
            let two8 = self.b.iconst(Type::I8, 2);
            self.b.store(MemFlags::aligned(1), t0b, enc_addr, 0);
            self.b.store(MemFlags::aligned(1), t1b, enc_addr, 1);
            self.b.store(MemFlags::aligned(1), two8, slot, sp.utf8_size_off as i32);
            self.b.jump(enc_done, &[]);

            self.b.switch_to_block(c3_bb);
            self.b.brif(lt3, b3_bb, &[], b4_bb, &[]);

            self.b.switch_to_block(b3_bb);
            let s12 = self.b.iconst(Type::I32, 12);
            let s6b = self.b.iconst(Type::I32, 6);
            let m3fb = self.b.iconst(Type::I32, 0x3f);
            let p_e0 = self.b.iconst(Type::I32, 0xe0);
            let p_80b = self.b.iconst(Type::I32, 0x80);
            let u0s = self.b.binary(BinaryOp::Ushr, ch, s12);
            let u0 = self.b.binary(BinaryOp::Bor, u0s, p_e0);
            let u1s = self.b.binary(BinaryOp::Ushr, ch, s6b);
            let u1m = self.b.binary(BinaryOp::Band, u1s, m3fb);
            let u1 = self.b.binary(BinaryOp::Bor, u1m, p_80b);
            let u2m = self.b.binary(BinaryOp::Band, ch, m3fb);
            let u2 = self.b.binary(BinaryOp::Bor, u2m, p_80b);
            let u0b = self.b.cast(CastOp::Trunc, Type::I8, u0);
            let u1b = self.b.cast(CastOp::Trunc, Type::I8, u1);
            let u2b = self.b.cast(CastOp::Trunc, Type::I8, u2);
            let three8 = self.b.iconst(Type::I8, 3);
            self.b.store(MemFlags::aligned(1), u0b, enc_addr, 0);
            self.b.store(MemFlags::aligned(1), u1b, enc_addr, 1);
            self.b.store(MemFlags::aligned(1), u2b, enc_addr, 2);
            self.b.store(MemFlags::aligned(1), three8, slot, sp.utf8_size_off as i32);
            self.b.jump(enc_done, &[]);

            self.b.switch_to_block(b4_bb);
            let s18 = self.b.iconst(Type::I32, 18);
            let s12c = self.b.iconst(Type::I32, 12);
            let s6c = self.b.iconst(Type::I32, 6);
            let m3fc = self.b.iconst(Type::I32, 0x3f);
            let p_f0 = self.b.iconst(Type::I32, 0xf0);
            let p_80c = self.b.iconst(Type::I32, 0x80);
            let w0s = self.b.binary(BinaryOp::Ushr, ch, s18);
            let w0 = self.b.binary(BinaryOp::Bor, w0s, p_f0);
            let w1s = self.b.binary(BinaryOp::Ushr, ch, s12c);
            let w1m = self.b.binary(BinaryOp::Band, w1s, m3fc);
            let w1 = self.b.binary(BinaryOp::Bor, w1m, p_80c);
            let w2s = self.b.binary(BinaryOp::Ushr, ch, s6c);
            let w2m = self.b.binary(BinaryOp::Band, w2s, m3fc);
            let w2 = self.b.binary(BinaryOp::Bor, w2m, p_80c);
            let w3m = self.b.binary(BinaryOp::Band, ch, m3fc);
            let w3 = self.b.binary(BinaryOp::Bor, w3m, p_80c);
            let w0b = self.b.cast(CastOp::Trunc, Type::I8, w0);
            let w1b = self.b.cast(CastOp::Trunc, Type::I8, w1);
            let w2b = self.b.cast(CastOp::Trunc, Type::I8, w2);
            let w3b = self.b.cast(CastOp::Trunc, Type::I8, w3);
            let four8 = self.b.iconst(Type::I8, 4);
            self.b.store(MemFlags::aligned(1), w0b, enc_addr, 0);
            self.b.store(MemFlags::aligned(1), w1b, enc_addr, 1);
            self.b.store(MemFlags::aligned(1), w2b, enc_addr, 2);
            self.b.store(MemFlags::aligned(1), w3b, enc_addr, 3);
            self.b.store(MemFlags::aligned(1), four8, slot, sp.utf8_size_off as i32);
            self.b.jump(enc_done, &[]);

            self.b.switch_to_block(enc_done);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if matches!(name.as_str(), "split_inclusive" | "rsplit" | "split_terminator")
            && values.len() == 2
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && values[1].1 == Tys::CHAR
        {
            let sp_opt = if name == "split_inclusive" {
                self.str_split_inclusive_char_iter_offsets(ret_ty)?
            } else if name == "split_terminator" {
                self.str_split_char_iter_offsets(ret_ty)?
            } else {
                self.str_rsplit_char_iter_offsets(ret_ty)?
            };
            if let Some(sp) = sp_opt {
                let (hptr, hlen) = self.pair(values[0].0, recv_ty)?;
                let ch = self.scalar(values[1].0, Tys::CHAR)?;
                let lay = self.lay(ret_ty)?;
                let slot = self.slot(lay.size, lay.align)?;
                let zero64 = self.b.iconst(Type::I64, 0);
                let zero8 = self.b.iconst(Type::I8, 0);
                let one8 = self.b.iconst(Type::I8, 1);
                self.b.store(MemFlags::aligned(8), zero64, slot, sp.start_off as i32);
                self.b.store(MemFlags::aligned(8), hlen, slot, sp.end_off as i32);
                let no_trailing = matches!(name.as_str(), "split_inclusive" | "split_terminator");
                let allow_val = if no_trailing { zero8 } else { one8 };
                self.b.store(MemFlags::aligned(1), allow_val, slot, sp.allow_trailing_off as i32);
                let fin_val = if no_trailing {
                    let is_empty = self.b.icmp(IntCC::Eq, hlen, zero64);
                    self.b.select(is_empty, one8, zero8)
                } else {
                    zero8
                };
                self.b.store(MemFlags::aligned(1), fin_val, slot, sp.finished_off as i32);
                self.b.store(MemFlags::aligned(8), hptr, slot, sp.haystack_off as i32);
                self.b.store(MemFlags::aligned(8), hlen, slot, (sp.haystack_off + 8) as i32);
                self.b.store(MemFlags::aligned(8), zero64, slot, sp.finger_off as i32);
                self.b.store(MemFlags::aligned(8), hlen, slot, sp.finger_back_off as i32);
                self.b.store(MemFlags::aligned(4), ch, slot, sp.needle_off as i32);
                let (ep, el) = self.emit_encode_char_utf8(ch)?;
                let enc_addr = self.ptr_add(slot, sp.utf8_encoded_off);
                let four64 = self.b.iconst(Type::I64, 4);
                self.b.memcpy(enc_addr, ep, four64);
                let el8 = self.b.cast(CastOp::Trunc, Type::I8, el);
                self.b.store(MemFlags::aligned(1), el8, slot, sp.utf8_size_off as i32);
                return self.canonical_owned(slot, ret_ty).map(Some);
            }
        }

        if name == "splitn"
            && values.len() == 3
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && values[1].1 == Tys::USIZE
            && values[2].1 == Tys::CHAR
            && let Some(sn) = self.str_splitn_char_iter_offsets(ret_ty)?
        {
            let sp = sn.sp;
            let (hptr, hlen) = self.pair(values[0].0, recv_ty)?;
            let count = self.scalar(values[1].0, Tys::USIZE)?;
            let ch = self.scalar(values[2].0, Tys::CHAR)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size, lay.align)?;
            let zero64 = self.b.iconst(Type::I64, 0);
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            self.b.store(MemFlags::aligned(8), zero64, slot, sp.start_off as i32);
            self.b.store(MemFlags::aligned(8), hlen, slot, sp.end_off as i32);
            self.b.store(MemFlags::aligned(1), one8, slot, sp.allow_trailing_off as i32);
            self.b.store(MemFlags::aligned(1), zero8, slot, sp.finished_off as i32);
            self.b.store(MemFlags::aligned(8), hptr, slot, sp.haystack_off as i32);
            self.b.store(MemFlags::aligned(8), hlen, slot, (sp.haystack_off + 8) as i32);
            self.b.store(MemFlags::aligned(8), zero64, slot, sp.finger_off as i32);
            self.b.store(MemFlags::aligned(8), hlen, slot, sp.finger_back_off as i32);
            self.b.store(MemFlags::aligned(4), ch, slot, sp.needle_off as i32);
            let (ep, el) = self.emit_encode_char_utf8(ch)?;
            let enc_addr = self.ptr_add(slot, sp.utf8_encoded_off);
            let four64 = self.b.iconst(Type::I64, 4);
            self.b.memcpy(enc_addr, ep, four64);
            let el8 = self.b.cast(CastOp::Trunc, Type::I8, el);
            self.b.store(MemFlags::aligned(1), el8, slot, sp.utf8_size_off as i32);
            self.b.store(MemFlags::aligned(8), count, slot, sn.count_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if name == "splitn"
            && values.len() == 3
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && values[1].1 == Tys::USIZE
            && let Some((sp, count_off)) = self.str_splitn_str_iter_offsets(ret_ty)?
            && let Some((nptr, nlen)) = self.str_pattern_as_slice(values[2], expr)?
        {
            let (hptr, hlen) = self.pair(values[0].0, recv_ty)?;
            let count = self.scalar(values[1].0, Tys::USIZE)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size, lay.align)?;
            let zero64 = self.b.iconst(Type::I64, 0);
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            let sz_v = self.b.iconst(Type::I64, lay.size as u128);
            self.b.memset(slot, zero8, sz_v);
            self.b.store(MemFlags::aligned(8), zero64, slot, sp.start_off as i32);
            self.b.store(MemFlags::aligned(8), hlen, slot, sp.end_off as i32);
            self.b.store(MemFlags::aligned(1), one8, slot, sp.allow_trailing_off as i32);
            self.b.store(MemFlags::aligned(1), zero8, slot, sp.finished_off as i32);
            self.b.store(MemFlags::aligned(8), hptr, slot, sp.haystack_off as i32);
            self.b.store(MemFlags::aligned(8), hlen, slot, (sp.haystack_off + 8) as i32);
            self.b.store(MemFlags::aligned(8), nptr, slot, sp.needle_off as i32);
            self.b.store(MemFlags::aligned(8), nlen, slot, (sp.needle_off + 8) as i32);
            self.b.store(MemFlags::aligned(8), count, slot, count_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if matches!(name.as_str(), "split" | "split_inclusive" | "split_terminator" | "splitn")
            && values.len() == if name == "splitn" { 3 } else { 2 }
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && let Some(sp) = self.str_split_pred_iter_offsets(ret_ty)?
            && let Some(&(pred, pred_ty)) = values.last()
            && pred_ty == sp.pred_ty
            && match name.as_str() {
                "split" => !sp.inclusive && !sp.terminator && sp.count_off.is_none(),
                "splitn" => sp.count_off.is_some() && values[1].1 == Tys::USIZE,
                "split_inclusive" => sp.inclusive,
                _ => sp.terminator,
            }
        {
            let (hptr, hlen) = self.pair(values[0].0, recv_ty)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let zero64 = self.b.iconst(Type::I64, 0);
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            let sz_v = self.b.iconst(Type::I64, lay.size.max(1) as u128);
            self.b.memset(slot, zero8, sz_v);
            self.b.store(MemFlags::aligned(8), zero64, slot, sp.start_off as i32);
            self.b.store(MemFlags::aligned(8), hlen, slot, sp.end_off as i32);
            let no_trailing = sp.inclusive || sp.terminator;
            let allow_v = if no_trailing { zero8 } else { one8 };
            self.b.store(MemFlags::aligned(1), allow_v, slot, sp.allow_trailing_off as i32);
            let fin_v = if no_trailing {
                let is_empty = self.b.icmp(IntCC::Eq, hlen, zero64);
                self.b.select(is_empty, one8, zero8)
            } else {
                zero8
            };
            self.b.store(MemFlags::aligned(1), fin_v, slot, sp.finished_off as i32);
            self.b.store(MemFlags::aligned(8), hptr, slot, sp.haystack_off as i32);
            self.b.store(MemFlags::aligned(8), hlen, slot, (sp.haystack_off + 8) as i32);
            if let Some(off) = sp.count_off {
                let count = self.scalar(values[1].0, Tys::USIZE)?;
                self.b.store(MemFlags::aligned(8), count, slot, off as i32);
            }
            let pred_dst = self.ptr_add(slot, sp.pred_off);
            self.store(Place::Mem(pred_dst, None), pred, sp.pred_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if name == "rsplitn"
            && values.len() == 3
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && values[1].1 == Tys::USIZE
            && values[2].1 == Tys::CHAR
            && let Some(sn) = self.str_rsplitn_char_iter_offsets(ret_ty)?
        {
            let sp = sn.sp;
            let (hptr, hlen) = self.pair(values[0].0, recv_ty)?;
            let count = self.scalar(values[1].0, Tys::USIZE)?;
            let ch = self.scalar(values[2].0, Tys::CHAR)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size, lay.align)?;
            let zero64 = self.b.iconst(Type::I64, 0);
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            self.b.store(MemFlags::aligned(8), zero64, slot, sp.start_off as i32);
            self.b.store(MemFlags::aligned(8), hlen, slot, sp.end_off as i32);
            self.b.store(MemFlags::aligned(1), one8, slot, sp.allow_trailing_off as i32);
            self.b.store(MemFlags::aligned(1), zero8, slot, sp.finished_off as i32);
            self.b.store(MemFlags::aligned(8), hptr, slot, sp.haystack_off as i32);
            self.b.store(MemFlags::aligned(8), hlen, slot, (sp.haystack_off + 8) as i32);
            self.b.store(MemFlags::aligned(8), zero64, slot, sp.finger_off as i32);
            self.b.store(MemFlags::aligned(8), hlen, slot, sp.finger_back_off as i32);
            self.b.store(MemFlags::aligned(4), ch, slot, sp.needle_off as i32);
            let (ep, el) = self.emit_encode_char_utf8(ch)?;
            let enc_addr = self.ptr_add(slot, sp.utf8_encoded_off);
            let four64 = self.b.iconst(Type::I64, 4);
            self.b.memcpy(enc_addr, ep, four64);
            let el8 = self.b.cast(CastOp::Trunc, Type::I8, el);
            self.b.store(MemFlags::aligned(1), el8, slot, sp.utf8_size_off as i32);
            self.b.store(MemFlags::aligned(8), count, slot, sn.count_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if matches!(name.as_str(), "split" | "split_inclusive" | "rsplit")
            && values.len() == 2
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && let Some(sp) = self.str_split_str_iter_offsets(ret_ty)?
            && let Some((nptr, nlen)) = self.str_pattern_as_slice(values[1], expr)?
        {
            let (hptr, hlen) = self.pair(values[0].0, recv_ty)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size, lay.align)?;
            let zero64 = self.b.iconst(Type::I64, 0);
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            let sz_v = self.b.iconst(Type::I64, lay.size as u128);
            self.b.memset(slot, zero8, sz_v);
            self.b.store(MemFlags::aligned(8), zero64, slot, sp.start_off as i32);
            self.b.store(MemFlags::aligned(8), hlen, slot, sp.end_off as i32);
            let allow_v = if sp.inclusive { zero8 } else { one8 };
            self.b.store(MemFlags::aligned(1), allow_v, slot, sp.allow_trailing_off as i32);
            let fin_v = if sp.inclusive {
                let is_empty = self.b.icmp(IntCC::Eq, hlen, zero64);
                self.b.select(is_empty, one8, zero8)
            } else {
                zero8
            };
            self.b.store(MemFlags::aligned(1), fin_v, slot, sp.finished_off as i32);
            self.b.store(MemFlags::aligned(8), hptr, slot, sp.haystack_off as i32);
            self.b.store(MemFlags::aligned(8), hlen, slot, (sp.haystack_off + 8) as i32);
            self.b.store(MemFlags::aligned(8), nptr, slot, sp.needle_off as i32);
            self.b.store(MemFlags::aligned(8), nlen, slot, (sp.needle_off + 8) as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if matches!(name.as_str(), "split" | "split_inclusive" | "rsplit")
            && values.len() == 2
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && self.world.tys.kind(values[1].1) == K::Array
            && self.world.tys.inner(values[1].1) == Tys::CHAR
            && let Some(sp) = self.str_split_char_arr_iter_offsets(ret_ty)?
        {
            let (hptr, hlen) = self.pair(values[0].0, recv_ty)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size, lay.align)?;
            let zero64 = self.b.iconst(Type::I64, 0);
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            let sz_v = self.b.iconst(Type::I64, lay.size as u128);
            self.b.memset(slot, zero8, sz_v);
            self.b.store(MemFlags::aligned(8), zero64, slot, sp.start_off as i32);
            self.b.store(MemFlags::aligned(8), hlen, slot, sp.end_off as i32);
            let allow_v = if sp.inclusive { zero8 } else { one8 };
            self.b.store(MemFlags::aligned(1), allow_v, slot, sp.allow_trailing_off as i32);
            let fin_v = if sp.inclusive {
                let is_empty = self.b.icmp(IntCC::Eq, hlen, zero64);
                self.b.select(is_empty, one8, zero8)
            } else {
                zero8
            };
            self.b.store(MemFlags::aligned(1), fin_v, slot, sp.finished_off as i32);
            self.b.store(MemFlags::aligned(8), hptr, slot, sp.haystack_off as i32);
            self.b.store(MemFlags::aligned(8), hlen, slot, (sp.haystack_off + 8) as i32);
            let ce_dst = self.ptr_add(slot, sp.char_eq_off);
            self.store(Place::Mem(ce_dst, None), values[1].0, values[1].1)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if name == "matches"
            && values.len() == 2
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && values[1].1 == Tys::CHAR
            && let Some(sp) = self.str_matches_char_iter_offsets(ret_ty)?
        {
            let (hptr, hlen) = self.pair(values[0].0, recv_ty)?;
            let ch = self.scalar(values[1].0, Tys::CHAR)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size, lay.align)?;
            let zero64 = self.b.iconst(Type::I64, 0);
            self.b.store(MemFlags::aligned(8), hptr, slot, sp.haystack_off as i32);
            self.b.store(MemFlags::aligned(8), hlen, slot, (sp.haystack_off + 8) as i32);
            self.b.store(MemFlags::aligned(8), zero64, slot, sp.finger_off as i32);
            self.b.store(MemFlags::aligned(8), hlen, slot, sp.finger_back_off as i32);
            self.b.store(MemFlags::aligned(4), ch, slot, sp.needle_off as i32);
            let (ep, el) = self.emit_encode_char_utf8(ch)?;
            let enc_addr = self.ptr_add(slot, sp.utf8_encoded_off);
            let four64 = self.b.iconst(Type::I64, 4);
            self.b.memcpy(enc_addr, ep, four64);
            let el8 = self.b.cast(CastOp::Trunc, Type::I8, el);
            self.b.store(MemFlags::aligned(1), el8, slot, sp.utf8_size_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if name == "matches"
            && values.len() == 2
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && let Some(mi) = self.str_matches_iter_offsets(ret_ty)?
            && let Some((nptr, nlen)) = self.str_pattern_as_slice(values[1], expr)?
        {
            let (hptr, hlen) = self.pair(values[0].0, recv_ty)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size, lay.align)?;
            let zero8 = self.b.iconst(Type::I8, 0);
            let zero64 = self.b.iconst(Type::I64, 0);
            let sz_v = self.b.iconst(Type::I64, lay.size as u128);
            self.b.memset(slot, zero8, sz_v);
            self.b.store(MemFlags::aligned(8), hptr, slot, mi.haystack_off as i32);
            self.b.store(MemFlags::aligned(8), hlen, slot, (mi.haystack_off + 8) as i32);
            self.b.store(MemFlags::aligned(8), nptr, slot, mi.needle_off as i32);
            self.b.store(MemFlags::aligned(8), nlen, slot, (mi.needle_off + 8) as i32);
            self.b.store(MemFlags::aligned(8), zero64, slot, mi.pos_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if matches!(name.as_str(), "match_indices" | "rmatch_indices")
            && values.len() == 2
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && values[1].1 == Tys::CHAR
            && let Some(sp) = self.str_match_indices_char_iter_offsets(ret_ty)?
        {
            let (hptr, hlen) = self.pair(values[0].0, recv_ty)?;
            let ch = self.scalar(values[1].0, Tys::CHAR)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size, lay.align)?;
            let zero64 = self.b.iconst(Type::I64, 0);
            self.b.store(MemFlags::aligned(8), hptr, slot, sp.haystack_off as i32);
            self.b.store(MemFlags::aligned(8), hlen, slot, (sp.haystack_off + 8) as i32);
            self.b.store(MemFlags::aligned(8), zero64, slot, sp.finger_off as i32);
            self.b.store(MemFlags::aligned(8), hlen, slot, sp.finger_back_off as i32);
            self.b.store(MemFlags::aligned(4), ch, slot, sp.needle_off as i32);
            let (ep, el) = self.emit_encode_char_utf8(ch)?;
            let enc_addr = self.ptr_add(slot, sp.utf8_encoded_off);
            let four64 = self.b.iconst(Type::I64, 4);
            self.b.memcpy(enc_addr, ep, four64);
            let el8 = self.b.cast(CastOp::Trunc, Type::I8, el);
            self.b.store(MemFlags::aligned(1), el8, slot, sp.utf8_size_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if name == "match_indices"
            && values.len() == 2
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && let Some(mi) = self.str_match_indices_iter_offsets(ret_ty)?
            && let Some((nptr, nlen)) = self.str_pattern_as_slice(values[1], expr)?
        {
            let (hptr, hlen) = self.pair(values[0].0, recv_ty)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size, lay.align)?;
            let zero8 = self.b.iconst(Type::I8, 0);
            let zero64 = self.b.iconst(Type::I64, 0);
            let sz_v = self.b.iconst(Type::I64, lay.size as u128);
            self.b.memset(slot, zero8, sz_v);
            self.b.store(MemFlags::aligned(8), hptr, slot, mi.haystack_off as i32);
            self.b.store(MemFlags::aligned(8), hlen, slot, (mi.haystack_off + 8) as i32);
            self.b.store(MemFlags::aligned(8), nptr, slot, mi.needle_off as i32);
            self.b.store(MemFlags::aligned(8), nlen, slot, (mi.needle_off + 8) as i32);
            self.b.store(MemFlags::aligned(8), zero64, slot, mi.pos_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))).as_str(),
                "alloc::collections::binary_heap::BinaryHeap" | "alloc::collections::BinaryHeap"
            )
        {
            let heap_ty = self.world.tys.inner(recv_ty);
            self.world.load_adt(self.world.tys.a(heap_ty));
            if let Some((data_off, data_ty)) = self.adt_field_by_name(heap_ty, "data")?
                && let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(data_ty)?
            {
                let elem_lay = self.lay(elem_ty)?;
                if name == "len" && values.len() == 1 && ret_ty == Tys::USIZE {
                    let hp = self.scalar(values[0].0, recv_ty)?;
                    let dp = self.ptr_add(hp, data_off);
                    let len = self.b.load(Type::I64, MemFlags::aligned(8), dp, len_off as i32);
                    return Ok(Some(V::Scalar(len)));
                }
                if name == "is_empty" && values.len() == 1 && ret_ty == Tys::BOOL {
                    let hp = self.scalar(values[0].0, recv_ty)?;
                    let dp = self.ptr_add(hp, data_off);
                    let len = self.b.load(Type::I64, MemFlags::aligned(8), dp, len_off as i32);
                    let zero = self.b.iconst(Type::I64, 0);
                    return Ok(Some(V::Scalar(self.b.icmp(IntCC::Eq, len, zero))));
                }
                if name == "clear" && values.len() == 1 && rk == K::RefMut && ret_ty == Tys::UNIT {
                    let hp = self.scalar(values[0].0, recv_ty)?;
                    let dp = self.ptr_add(hp, data_off);
                    let zero = self.b.iconst(Type::I64, 0);
                    if self.needs_drop(elem_ty)? {
                        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), dp, ptr_off as i32);
                        let len = self.b.load(Type::I64, MemFlags::aligned(8), dp, len_off as i32);
                        self.b.store(MemFlags::aligned(8), zero, dp, len_off as i32);
                        let idx_var = self.b.declare_var(Type::I64);
                        self.b.def_var(idx_var, zero);
                        let hdr = self.b.create_block();
                        let body = self.b.create_block();
                        let done = self.b.create_block();
                        self.b.jump(hdr, &[]);
                        self.b.switch_to_block(hdr);
                        let i = self.b.use_var(idx_var);
                        let more = self.b.icmp(IntCC::Ult, i, len);
                        self.b.brif(more, body, &[], done, &[]);
                        self.b.switch_to_block(body);
                        let ep = if elem_lay.size == 0 {
                            ptr
                        } else {
                            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                            let off = self.b.binary(BinaryOp::Imul, i, es);
                            let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                            self.b.binary(BinaryOp::Iadd, ptr, off_p)
                        };
                        self.drop_glue(ep, elem_ty, None)?;
                        let one = self.b.iconst(Type::I64, 1);
                        let ni = self.b.binary(BinaryOp::Iadd, i, one);
                        self.b.def_var(idx_var, ni);
                        self.b.jump(hdr, &[]);
                        self.b.switch_to_block(done);
                    } else {
                        self.b.store(MemFlags::aligned(8), zero, dp, len_off as i32);
                    }
                    return Ok(Some(V::Zst));
                }
                if matches!(name.as_str(), "peek" | "peek_mut")
                    && values.len() == 1
                    && self.is_option_ty(ret_ty)
                    && let item_ty = self.world.tys.arg(ret_ty, 0)
                    && {
                        if name == "peek" {
                            item_ty == self.world.tys.reference(elem_ty, false)
                        } else {
                            rk == K::RefMut && self.peek_mut_offsets(item_ty)?.is_some_and(|o| o.elem_ty == elem_ty)
                        }
                    }
                    && let Some(some_v) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "Some")
                    && let Some(none_v) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "None")
                {
                    let hp = self.scalar(values[0].0, recv_ty)?;
                    let dp = self.ptr_add(hp, data_off);
                    let len = self.b.load(Type::I64, MemFlags::aligned(8), dp, len_off as i32);
                    let zero = self.b.iconst(Type::I64, 0);
                    let non_empty = self.b.icmp(IntCC::Ne, len, zero);
                    let dest = self.dest(ret_ty)?;
                    let some_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join = self.b.create_block();
                    self.b.brif(non_empty, some_bb, &[], none_bb, &[]);
                    self.b.switch_to_block(some_bb);
                    let item = if name == "peek_mut" {
                        let offsets = self.peek_mut_offsets(item_ty)?.unwrap();
                        let item_lay = self.lay(item_ty)?;
                        let slot = self.slot(item_lay.size, item_lay.align)?;
                        self.b.store(MemFlags::aligned(8), hp, slot, offsets.heap as i32);
                        if offsets.original_len_direct {
                            let tag_none = self.b.iconst(Type::I8, 1);
                            self.b.store(MemFlags::aligned(1), tag_none, slot, offsets.original_len as i32);
                        } else {
                            self.b.store(MemFlags::aligned(8), zero, slot, offsets.original_len as i32);
                        }
                        self.canonical_owned(slot, item_ty)?
                    } else {
                        V::Scalar(self.b.load(Type::Ptr, MemFlags::aligned(8), dp, ptr_off as i32))
                    };
                    let sv = self.construct(ret_ty, some_v, &[item])?;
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
                if name == "push"
                    && values.len() == 2
                    && rk == K::RefMut
                    && values[1].1 == elem_ty
                    && ret_ty == Tys::UNIT
                    && (self.is_inline_total_ord(elem_ty) || self.has_ord_impl(elem_ty))
                    && let Some(ord_def) = self.world.path_def("core::cmp::Ordering")
                    && let Some(less_v) = self.adt_variant_by_name(ord_def, "Less")
                    && (elem_lay.size == 0
                        || (self.alloc_import("__rust_alloc").is_some() && self.alloc_import("__rust_realloc").is_some()))
                {
                    let ord_ty = self.world.tys.adt(ord_def, &[]);
                    let hp = self.scalar(values[0].0, recv_ty)?;
                    let dp = self.ptr_add(hp, data_off);
                    let one64 = self.b.iconst(Type::I64, 1);
                    self.emit_vec_grow(dp, ptr_off, cap_off, len_off, elem_ty, one64)?;
                    let buf = self.b.load(Type::Ptr, MemFlags::aligned(8), dp, ptr_off as i32);
                    let old_len = self.b.load(Type::I64, MemFlags::aligned(8), dp, len_off as i32);
                    if elem_lay.size > 0 {
                        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                        let off = self.b.binary(BinaryOp::Imul, old_len, es);
                        let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                        let dst = self.b.binary(BinaryOp::Iadd, buf, off_p);
                        self.store(Place::Mem(dst, None), values[1].0, elem_ty)?;
                    }
                    let new_len = self.b.binary(BinaryOp::Iadd, old_len, one64);
                    self.b.store(MemFlags::aligned(8), new_len, dp, len_off as i32);
                    if elem_lay.size > 0 {
                        let tmp_slot = self.slot(elem_lay.size, elem_lay.align)?;
                        let pos_var = self.b.declare_var(Type::I64);
                        self.b.def_var(pos_var, old_len);
                        let zero64 = self.b.iconst(Type::I64, 0);
                        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                        let hdr = self.b.create_block();
                        let cmp_bb = self.b.create_block();
                        let swap_bb = self.b.create_block();
                        let done = self.b.create_block();
                        self.b.jump(hdr, &[]);
                        self.b.switch_to_block(hdr);
                        let pos = self.b.use_var(pos_var);
                        let has_parent = self.b.icmp(IntCC::Ugt, pos, zero64);
                        self.b.brif(has_parent, cmp_bb, &[], done, &[]);
                        self.b.switch_to_block(cmp_bb);
                        let pm1 = self.b.binary(BinaryOp::Isub, pos, one64);
                        let parent = self.b.binary(BinaryOp::Ushr, pm1, one64);
                        let par_off_b = self.b.binary(BinaryOp::Imul, parent, es);
                        let par_off = self.b.cast(CastOp::Bitcast, Type::Ptr, par_off_b);
                        let pos_off_b = self.b.binary(BinaryOp::Imul, pos, es);
                        let pos_off = self.b.cast(CastOp::Bitcast, Type::Ptr, pos_off_b);
                        let par_ptr = self.b.binary(BinaryOp::Iadd, buf, par_off);
                        let pos_ptr = self.b.binary(BinaryOp::Iadd, buf, pos_off);
                        let cv = self.emit_value_cmp(Place::Mem(par_ptr, None), Place::Mem(pos_ptr, None), elem_ty, ord_ty, expr)?;
                        let cp = self.spill(cv, ord_ty)?;
                        let is_lt = self
                            .variant_test(cp, ord_ty, less_v)?
                            .ok_or(crate::Error::Unsupported("Ordering::Less", expr))?;
                        self.b.brif(is_lt, swap_bb, &[], done, &[]);
                        self.b.switch_to_block(swap_bb);
                        self.b.memcpy(tmp_slot, par_ptr, es);
                        self.b.memcpy(par_ptr, pos_ptr, es);
                        self.b.memcpy(pos_ptr, tmp_slot, es);
                        self.b.def_var(pos_var, parent);
                        self.b.jump(hdr, &[]);
                        self.b.switch_to_block(done);
                    }
                    return Ok(Some(V::Zst));
                }
                if name == "pop"
                    && values.len() == 1
                    && rk == K::RefMut
                    && self.world.tys.kind(ret_ty) == K::Adt
                    && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
                    && self.world.tys.args_of(ret_ty) == [elem_ty]
                    && (self.is_inline_total_ord(elem_ty) || self.has_ord_impl(elem_ty))
                    && let Some(some_v) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "Some")
                    && let Some(none_v) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "None")
                {
                    let hp = self.scalar(values[0].0, recv_ty)?;
                    let dp = self.ptr_add(hp, data_off);
                    let len = self.b.load(Type::I64, MemFlags::aligned(8), dp, len_off as i32);
                    let zero64 = self.b.iconst(Type::I64, 0);
                    let one64 = self.b.iconst(Type::I64, 1);
                    let non_empty = self.b.icmp(IntCC::Ne, len, zero64);
                    let dest = self.dest(ret_ty)?;
                    let pop_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join = self.b.create_block();
                    self.b.brif(non_empty, pop_bb, &[], none_bb, &[]);
                    self.b.switch_to_block(pop_bb);
                    let new_len = self.b.binary(BinaryOp::Isub, len, one64);
                    self.b.store(MemFlags::aligned(8), new_len, dp, len_off as i32);
                    let buf = self.b.load(Type::Ptr, MemFlags::aligned(8), dp, ptr_off as i32);
                    let out_slot = self.slot(elem_lay.size.max(1), elem_lay.align)?;
                    if elem_lay.size > 0 {
                        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                        self.b.memcpy(out_slot, buf, es);
                        let has_rem = self.b.icmp(IntCC::Ugt, new_len, zero64);
                        let sift_init = self.b.create_block();
                        let pop_done = self.b.create_block();
                        self.b.brif(has_rem, sift_init, &[], pop_done, &[]);
                        self.b.switch_to_block(sift_init);
                        let last_off_b = self.b.binary(BinaryOp::Imul, new_len, es);
                        let last_off = self.b.cast(CastOp::Bitcast, Type::Ptr, last_off_b);
                        let last_ptr = self.b.binary(BinaryOp::Iadd, buf, last_off);
                        self.b.memcpy(buf, last_ptr, es);
                        self.sift_heap_root(buf, new_len, elem_ty, expr)?;
                        self.b.jump(pop_done, &[]);
                        self.b.switch_to_block(pop_done);
                    }
                    let popped = self.read(Place::Mem(out_slot, None), elem_ty)?;
                    let sv = self.construct(ret_ty, some_v, &[popped])?;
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
        if matches!(name.as_str(), "all" | "any") && values.len() == 2 && rk == K::RefMut && ret_ty == Tys::BOOL {
            let iter_ty = self.world.tys.inner(recv_ty);
            let pred_ty = values[1].1;
            let pred_k = self.world.tys.kind(pred_ty);
            if (matches!(pred_k, K::Closure | K::FnPtr | K::FnDef)
                || (pred_k.is_ref() && self.world.tys.kind(self.world.tys.inner(pred_ty)) == K::Closure))
                && let Some(item_ty) = self.iter_item_ty(iter_ty)?
                && let Some(opt_def) = self.world.prelude_def("Option", true)
                && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
            {
                let is_all = name == "all";
                let item_opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
                let iter_addr = self.scalar(values[0].0, recv_ty)?;
                let pred_lay = self.lay(pred_ty)?;
                let pred_slot = if pred_lay.size > 0 {
                    let s = self.slot(pred_lay.size, pred_lay.align.max(1))?;
                    self.store(Place::Mem(s, None), values[1].0, pred_ty)?;
                    Some(s)
                } else {
                    None
                };
                let pred_val = match pred_slot {
                    Some(s) => V::Mem(s),
                    None => values[1].0,
                };
                let res_var = self.b.declare_var(Type::I8);
                let init_b = self.b.iconst(Type::I8, if is_all { 1 } else { 0 });
                self.b.def_var(res_var, init_b);
                let loop_bb = self.b.create_block();
                let check_bb = self.b.create_block();
                let short_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.jump(loop_bb, &[]);

                self.b.switch_to_block(loop_bb);
                let Some(next_opt) = self.emit_iter_next(iter_addr, iter_ty, item_opt_ty, expr)? else {
                    return Ok(None);
                };
                if !self.dead() {
                    let np = self.spill(next_opt, item_opt_ty)?;
                    let Some(is_some) = self.variant_test(np, item_opt_ty, some_v)? else {
                        return Ok(None);
                    };
                    self.b.brif(is_some, check_bb, &[], done_bb, &[]);
                    self.b.switch_to_block(check_bb);
                    let item_p = self.project_field_any(np, item_opt_ty, some_v, 0, expr)?;
                    let item_v = self.read(item_p, item_ty)?;
                    let pred_res = self.call_callable_val(pred_val, pred_ty, &[(item_v, item_ty)], Tys::BOOL, expr)?;
                    if !self.dead() {
                        let pb = self.scalar(pred_res, Tys::BOOL)?;
                        if is_all {
                            self.b.brif(pb, loop_bb, &[], short_bb, &[]);
                        } else {
                            self.b.brif(pb, short_bb, &[], loop_bb, &[]);
                        }
                    }
                }
                self.b.switch_to_block(short_bb);
                let short_v = self.b.iconst(Type::I8, if is_all { 0 } else { 1 });
                self.b.def_var(res_var, short_v);
                self.b.jump(done_bb, &[]);

                self.b.switch_to_block(done_bb);
                if self.needs_drop(pred_ty)? {
                    let pa = match pred_slot {
                        Some(s) => s,
                        None => self.b.iconst(Type::Ptr, pred_lay.align.max(1) as u128),
                    };
                    let pad = self.cleanup_pad()?;
                    self.drop_glue(pa, pred_ty, pad)?;
                }
                return Ok(Some(V::Scalar(self.b.use_var(res_var))));
            }
        }
        if name == "nth"
            && values.len() == 2
            && rk == K::RefMut
            && values[1].1 == Tys::USIZE
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
        {
            let iter_ty = self.world.tys.inner(recv_ty);
            if let Some(item_ty) = self.iter_item_ty(iter_ty)?
                && self.world.tys.args_of(ret_ty) == [item_ty]
                && let Some(some_v) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "Some")
                && let Some(none_v) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "None")
            {
                let iter_addr = self.scalar(values[0].0, recv_ty)?;
                let n_init = self.scalar(values[1].0, Tys::USIZE)?;
                let rem_var = self.b.declare_var(Type::I64);
                self.b.def_var(rem_var, n_init);
                let dest = self.dest(ret_ty)?;
                let loop_bb = self.b.create_block();
                let check_bb = self.b.create_block();
                let skip_bb = self.b.create_block();
                let found_bb = self.b.create_block();
                let none_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                let zero64 = self.b.iconst(Type::I64, 0);
                let one64 = self.b.iconst(Type::I64, 1);
                self.b.jump(loop_bb, &[]);

                self.b.switch_to_block(loop_bb);
                let Some(next_opt) = self.emit_iter_next(iter_addr, iter_ty, ret_ty, expr)? else {
                    return Ok(None);
                };
                if !self.dead() {
                    let np = self.spill(next_opt, ret_ty)?;
                    let Some(is_some) = self.variant_test(np, ret_ty, some_v)? else {
                        return Ok(None);
                    };
                    self.b.brif(is_some, check_bb, &[], none_bb, &[]);
                    self.b.switch_to_block(check_bb);
                    let rem = self.b.use_var(rem_var);
                    let is_zero = self.b.icmp(IntCC::Eq, rem, zero64);
                    self.b.brif(is_zero, found_bb, &[], skip_bb, &[]);

                    self.b.switch_to_block(skip_bb);
                    if self.needs_drop(item_ty)? {
                        let ip = self.project_field_any(np, ret_ty, some_v, 0, expr)?;
                        let ia = self.place_addr(ip, item_ty, expr)?;
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(ia, item_ty, pad)?;
                    }
                    if !self.dead() {
                        let nrem = self.b.binary(BinaryOp::Isub, rem, one64);
                        self.b.def_var(rem_var, nrem);
                        self.b.jump(loop_bb, &[]);
                    }

                    self.b.switch_to_block(found_bb);
                    let fv = self.read(np, ret_ty)?;
                    if let Some(d) = dest {
                        self.store(d, fv, ret_ty)?;
                    }
                    self.b.jump(done_bb, &[]);
                }
                self.b.switch_to_block(none_bb);
                let nv = self.construct(ret_ty, none_v, &[])?;
                if let Some(d) = dest {
                    self.store(d, nv, ret_ty)?;
                }
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(done_bb);
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }
        if name == "advance_by"
            && values.len() == 2
            && rk == K::RefMut
            && values[1].1 == Tys::USIZE
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
            && let Some(res_def) = self.world.prelude_def("Result", true)
            && let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok")
            && let Some(err_v) = self.adt_variant_by_name(res_def, "Err")
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
        {
            let iter_ty = self.world.tys.inner(recv_ty);
            if let Some(item_ty) = self.iter_item_ty(iter_ty)? {
                let item_opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
                let iter_addr = self.scalar(values[0].0, recv_ty)?;
                let n0 = self.scalar(values[1].0, Tys::USIZE)?;
                let rem_var = self.b.declare_var(Type::I64);
                self.b.def_var(rem_var, n0);
                let zero64 = self.b.iconst(Type::I64, 0);
                let one64 = self.b.iconst(Type::I64, 1);
                let dest = self.dest(ret_ty)?;
                let hdr = self.b.create_block();
                let step = self.b.create_block();
                let got = self.b.create_block();
                let ok_bb = self.b.create_block();
                let err_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(hdr);
                let rem = self.b.use_var(rem_var);
                let more = self.b.icmp(IntCC::Ne, rem, zero64);
                self.b.brif(more, step, &[], ok_bb, &[]);
                self.b.switch_to_block(step);
                if let Some(iv) = self.emit_iter_next(iter_addr, iter_ty, item_opt_ty, expr)? {
                    let ip = self.spill(iv, item_opt_ty)?;
                    if let Some(is_some) = self.variant_test(ip, item_opt_ty, some_v)? {
                        self.b.brif(is_some, got, &[], err_bb, &[]);
                        self.b.switch_to_block(got);
                        if self.needs_drop(item_ty)? {
                            let item_p = self.project_field_any(ip, item_opt_ty, some_v, 0, expr)?;
                            let item_a = self.place_addr(item_p, item_ty, expr)?;
                            self.drop_glue(item_a, item_ty, None)?;
                        }
                        if !self.dead() {
                            let nr = self.b.binary(BinaryOp::Isub, rem, one64);
                            self.b.def_var(rem_var, nr);
                            self.b.jump(hdr, &[]);
                        }
                        self.b.switch_to_block(ok_bb);
                        let ov = self.construct(ret_ty, ok_v, &[V::Zst])?;
                        if let Some(d) = dest {
                            self.store(d, ov, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(err_bb);
                        let r_left = self.b.use_var(rem_var);
                        let err_ty = self.world.tys.arg(ret_ty, 1);
                        let nz_slot = self.slot(8, 8)?;
                        self.b.store(MemFlags::aligned(8), r_left, nz_slot, 0);
                        let nz_v = self.canonical_owned(nz_slot, err_ty)?;
                        let ev = self.construct(ret_ty, err_v, &[nz_v])?;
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
        }
        if matches!(name.as_str(), "cmp" | "partial_cmp" | "eq" | "ne")
            && values.len() == 2
            && !rk.is_ref()
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
            && let Some(it1) = self.iter_item_ty(recv_ty)?
        {
            let partial = name == "partial_cmp";
            let is_cmp = partial || name == "cmp";
            let ordering = if partial {
                let item_kind = self.world.tys.kind(it1);
                if !(item_kind.is_int() || matches!(item_kind, K::Char | K::Bool))
                    || self.world.tys.kind(ret_ty) != K::Adt
                    || self.world.tys.a(ret_ty) != opt_def
                {
                    return Ok(None);
                }
                self.world.tys.arg(ret_ty, 0)
            } else {
                ret_ty
            };
            let ok_ret = if is_cmp {
                self.world.tys.kind(ordering) == K::Adt && self.world.path_eq(self.world.tys.a(ordering), "core::cmp::Ordering")
            } else {
                ret_ty == Tys::BOOL
            };
            let second_iter = if !ok_ret {
                None
            } else if self.iter_item_ty(values[1].1)?.is_some() {
                Some(values[1])
            } else if self.world.tys.kind(values[1].1).is_ref()
                && let Some((ptr, len, elem)) = self.extract_slice_pair(values[1].0, values[1].1, self.world.tys.inner(values[1].1))?
                && let Some(siter_def) = self.world.path_def("core::slice::iter::Iter")
            {
                let gargs: Vec<Ty> = self
                    .world
                    .param_kinds(siter_def)
                    .map(|ks| {
                        ks.iter()
                            .map(|&k| {
                                if k == nanorust_export::schema::PARAM_LIFETIME {
                                    Tys::REGION
                                } else {
                                    elem
                                }
                            })
                            .collect()
                    })
                    .unwrap_or_else(|| vec![Tys::REGION, elem]);
                let siter_ty = self.world.tys.adt(siter_def, &gargs);
                self.construct_slice_iter(ptr, len, siter_ty)?.map(|iv| (iv, siter_ty))
            } else if let Some(vi_def) = self.world.path_def("alloc::vec::into_iter::IntoIter")
                && let Some((_, _, _, elem)) = self.vec_field_offsets(values[1].1)?
            {
                let vargs = self.world.tys.args_of(values[1].1).to_vec();
                let vi_ty = if vargs.len() >= 2 {
                    self.world.tys.adt(vi_def, &vargs)
                } else {
                    self.world.tys.adt(vi_def, &[elem])
                };
                self.try_lower_into_iter_val(values[1].0, values[1].1, vi_ty)?.map(|iv| (iv, vi_ty))
            } else if let Some(tr) = self.world.prelude_def("IntoIterator", true)
                && let Some(hash) = self.world.def_hash.get(&tr).copied()
                && let Some(dst) = self.world.normalize(hash, values[1].1, "IntoIter")
                && self.iter_item_ty(dst)? == Some(it1)
            {
                self.try_lower_into_iter_val(values[1].0, values[1].1, dst)?.map(|v| (v, dst))
            } else {
                None
            };
            if ok_ret
                && let Some((val2, ty2)) = second_iter
                && let Some(it2) = self.iter_item_ty(ty2)?
                && it1 == it2
            {
                let opt_ty = self.world.tys.adt(opt_def, &[it1]);
                let p1 = self.spill(values[0].0, recv_ty)?;
                let a1 = self.place_addr(p1, recv_ty, expr)?;
                let p2 = self.spill(val2, ty2)?;
                let a2 = self.place_addr(p2, ty2, expr)?;
                let res_var = self.b.declare_var(Type::I8);
                let eq_val = if is_cmp {
                    self.b.iconst(Type::I8, 0)
                } else if name == "eq" {
                    self.b.iconst(Type::I8, 1)
                } else {
                    self.b.iconst(Type::I8, 0)
                };
                self.b.def_var(res_var, eq_val);
                let loop_bb = self.b.create_block();
                let a_some_bb = self.b.create_block();
                let a_none_bb = self.b.create_block();
                let both_bb = self.b.create_block();
                let diff_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.jump(loop_bb, &[]);
                self.b.switch_to_block(loop_bb);
                if let (Some(o1), Some(o2)) = (
                    self.emit_iter_next(a1, recv_ty, opt_ty, expr)?,
                    self.emit_iter_next(a2, ty2, opt_ty, expr)?,
                ) {
                    let o1p = self.spill(o1, opt_ty)?;
                    let o2p = self.spill(o2, opt_ty)?;
                    if let (Some(s1), Some(s2)) = (self.variant_test(o1p, opt_ty, some_v)?, self.variant_test(o2p, opt_ty, some_v)?) {
                        self.b.brif(s1, a_some_bb, &[], a_none_bb, &[]);
                        self.b.switch_to_block(a_none_bb);
                        let only2_bb = self.b.create_block();
                        self.b.brif(s2, only2_bb, &[], done_bb, &[]);
                        self.b.switch_to_block(only2_bb);
                        if self.needs_drop(it1)? {
                            let f2 = self.project_field_any(o2p, opt_ty, some_v, 0, expr)?;
                            let fa2 = self.place_addr(f2, it1, expr)?;
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(fa2, it1, pad)?;
                        }
                        if !self.dead() {
                            let r_a_short = if is_cmp {
                                self.b.iconst(Type::I8, (-1i8 as u8) as u128)
                            } else if name == "eq" {
                                self.b.iconst(Type::I8, 0)
                            } else {
                                self.b.iconst(Type::I8, 1)
                            };
                            self.b.def_var(res_var, r_a_short);
                            self.b.jump(done_bb, &[]);
                        }

                        self.b.switch_to_block(a_some_bb);
                        let only1_bb = self.b.create_block();
                        self.b.brif(s2, both_bb, &[], only1_bb, &[]);
                        self.b.switch_to_block(only1_bb);
                        if self.needs_drop(it1)? {
                            let f1 = self.project_field_any(o1p, opt_ty, some_v, 0, expr)?;
                            let fa1 = self.place_addr(f1, it1, expr)?;
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(fa1, it1, pad)?;
                        }
                        if !self.dead() {
                            let r_b_short = if is_cmp {
                                self.b.iconst(Type::I8, 1)
                            } else if name == "eq" {
                                self.b.iconst(Type::I8, 0)
                            } else {
                                self.b.iconst(Type::I8, 1)
                            };
                            self.b.def_var(res_var, r_b_short);
                            self.b.jump(done_bb, &[]);
                        }

                        self.b.switch_to_block(both_bb);
                        let f1 = self.project_field_any(o1p, opt_ty, some_v, 0, expr)?;
                        let f2 = self.project_field_any(o2p, opt_ty, some_v, 0, expr)?;
                        if is_cmp {
                            let ord_v = self.emit_value_cmp(f1, f2, it1, ordering, expr)?;
                            let ord_sc = self.scalar(ord_v, ordering)?;
                            if self.needs_drop(it1)? {
                                let fa1 = self.place_addr(f1, it1, expr)?;
                                let fa2 = self.place_addr(f2, it1, expr)?;
                                let pad = self.cleanup_pad()?;
                                self.drop_glue(fa1, it1, pad)?;
                                if !self.dead() {
                                    self.drop_glue(fa2, it1, pad)?;
                                }
                            }
                            if !self.dead() {
                                let zero8 = self.b.iconst(Type::I8, 0);
                                let is_eq = self.b.icmp(IntCC::Eq, ord_sc, zero8);
                                self.b.def_var(res_var, ord_sc);
                                self.b.brif(is_eq, loop_bb, &[], diff_bb, &[]);
                            }
                            self.b.switch_to_block(diff_bb);
                            self.b.jump(done_bb, &[]);
                        } else {
                            let fa1 = self.place_addr(f1, it1, expr)?;
                            let fa2 = self.place_addr(f2, it1, expr)?;
                            let it1_ref = self.world.tys.reference(it1, false);
                            let eq_opt =
                                if let Some(v) = self.try_inline_eq((V::Scalar(fa1), it1_ref), (V::Scalar(fa2), it1_ref), false, expr)? {
                                    Some(self.scalar(v, Tys::BOOL)?)
                                } else if let Some(peq) = self.world.lang_def("eq").or_else(|| self.world.path_def("core::cmp::PartialEq"))
                                    && let Some(eq_m) = self.world.trait_method(peq, "eq")
                                    && let Some((impl_fn, rlist)) = self.world.resolve_trait_call(eq_m, &[it1, it1])
                                {
                                    let rargs = self.world.tys.tuple(&rlist);
                                    if !self.world.ext.def_src.contains_key(&impl_fn) || self.world.ext_mono(impl_fn, rargs).is_some() {
                                        let abi = self.abi_for(impl_fn, rargs, expr)?;
                                        let v = self.call_args(&abi, &[(V::Scalar(fa1), it1_ref), (V::Scalar(fa2), it1_ref)], Tys::BOOL)?;
                                        Some(self.scalar(v, Tys::BOOL)?)
                                    } else {
                                        None
                                    }
                                } else {
                                    None
                                };
                            if let Some(is_eq) = eq_opt {
                                if self.needs_drop(it1)? {
                                    let pad = self.cleanup_pad()?;
                                    self.drop_glue(fa1, it1, pad)?;
                                    if !self.dead() {
                                        self.drop_glue(fa2, it1, pad)?;
                                    }
                                }
                                if !self.dead() {
                                    self.b.brif(is_eq, loop_bb, &[], diff_bb, &[]);
                                }
                                self.b.switch_to_block(diff_bb);
                                let r_diff = if name == "eq" {
                                    self.b.iconst(Type::I8, 0)
                                } else {
                                    self.b.iconst(Type::I8, 1)
                                };
                                self.b.def_var(res_var, r_diff);
                                self.b.jump(done_bb, &[]);
                            } else {
                                return Ok(None);
                            }
                        }

                        self.b.switch_to_block(done_bb);
                        if self.needs_drop(recv_ty)? {
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(a1, recv_ty, pad)?;
                        }
                        if !self.dead() && self.needs_drop(ty2)? {
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(a2, ty2, pad)?;
                        }
                        let result = V::Scalar(self.b.use_var(res_var));
                        if partial {
                            return self.construct(ret_ty, some_v, &[result]).map(Some);
                        }
                        return Ok(Some(result));
                    }
                }
            }
        }
        if matches!((name.as_str(), values.len()), ("try_fold", 3) | ("try_for_each", 2))
            && rk == K::RefMut
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
            && self.world.tys.kind(ret_ty) == K::Adt
            && (self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
                || self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty)))
        {
            let iter_ty = self.world.tys.inner(recv_ty);
            let for_each = name == "try_for_each";
            let (init, acc_ty) = if for_each { (V::Zst, Tys::UNIT) } else { values[1] };
            let (f, f_ty) = values[values.len() - 1];
            let f_k = self.world.tys.kind(f_ty);
            let is_res = self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty));
            let ok_vname = if is_res { "Ok" } else { "Some" };
            if matches!(f_k, K::Closure | K::FnPtr | K::FnDef)
                && let Some(item_ty) = self.iter_item_ty(iter_ty)?
                && let Some(ok_v) = self.adt_variant_by_name(self.world.tys.a(ret_ty), ok_vname)
                && self.world.tys.args_of(ret_ty).first().copied() == Some(acc_ty)
            {
                let item_opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
                let iter_addr = self.scalar(values[0].0, recv_ty)?;
                let acc_lay = self.lay(acc_ty)?;
                let acc_slot = self.slot(acc_lay.size.max(1), acc_lay.align.max(1))?;
                self.store(Place::Mem(acc_slot, None), init, acc_ty)?;
                let f_place = self.spill(f, f_ty)?;
                let dest = self.dest(ret_ty)?;
                let loop_bb = self.b.create_block();
                let step_bb = self.b.create_block();
                let cont_bb = self.b.create_block();
                let brk_bb = self.b.create_block();
                let done_ok_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.jump(loop_bb, &[]);
                self.b.switch_to_block(loop_bb);
                if let Some(iv) = self.emit_iter_next(iter_addr, iter_ty, item_opt_ty, expr)? {
                    let ip = self.spill(iv, item_opt_ty)?;
                    if let Some(is_some) = self.variant_test(ip, item_opt_ty, some_v)? {
                        self.b.brif(is_some, step_bb, &[], done_ok_bb, &[]);
                        self.b.switch_to_block(step_bb);
                        let item_p = self.project_field_any(ip, item_opt_ty, some_v, 0, expr)?;
                        let item_v = self.read(item_p, item_ty)?;
                        let cur_acc = self.read(Place::Mem(acc_slot, None), acc_ty)?;
                        let step_args = [(cur_acc, acc_ty), (item_v, item_ty)];
                        let args = &step_args[usize::from(for_each)..];
                        let step_r = match f_k {
                            K::Closure => self.call_closure_place(f_place, f_ty, args, expr)?,
                            K::FnPtr => {
                                let fv = self.read(f_place, f_ty)?;
                                self.call_fn_ptr_values(fv, f_ty, args, ret_ty, expr)?
                            }
                            K::FnDef => {
                                let fdef = self.world.tys.a(f_ty);
                                let fargs = self.world.tys.args_small(f_ty);
                                if let Some(v) = self.try_lower_std_call(fdef, args, ret_ty, expr)? {
                                    v
                                } else {
                                    let fargs_ty = self.world.tys.tuple(&fargs);
                                    let abi = self.abi_for(fdef, fargs_ty, expr)?;
                                    self.call_args(&abi, args, ret_ty)?
                                }
                            }
                            _ => unreachable!(),
                        };
                        if !self.dead() {
                            let sp = self.spill(step_r, ret_ty)?;
                            if let Some(is_ok) = self.variant_test(sp, ret_ty, ok_v)? {
                                self.b.brif(is_ok, cont_bb, &[], brk_bb, &[]);
                                self.b.switch_to_block(cont_bb);
                                let next_ap = self.project_field_any(sp, ret_ty, ok_v, 0, expr)?;
                                let next_av = self.read(next_ap, acc_ty)?;
                                self.store(Place::Mem(acc_slot, None), next_av, acc_ty)?;
                                self.b.jump(loop_bb, &[]);
                                self.b.switch_to_block(brk_bb);
                                let bv = self.read(sp, ret_ty)?;
                                if let Some(d) = dest {
                                    self.store(d, bv, ret_ty)?;
                                }
                                self.b.jump(join, &[]);
                                self.b.switch_to_block(done_ok_bb);
                                let fin_acc = self.read(Place::Mem(acc_slot, None), acc_ty)?;
                                let ov = self.construct(ret_ty, ok_v, &[fin_acc])?;
                                if let Some(d) = dest {
                                    self.store(d, ov, ret_ty)?;
                                }
                                self.b.jump(join, &[]);
                                self.b.switch_to_block(join);
                                if self.needs_drop(f_ty)? {
                                    let addr = self.place_addr(f_place, f_ty, expr)?;
                                    let pad = self.cleanup_pad()?;
                                    self.drop_glue(addr, f_ty, pad)?;
                                }
                                return match dest {
                                    Some(d) => self.read(d, ret_ty).map(Some),
                                    None => Ok(Some(V::Zst)),
                                };
                            }
                        }
                    }
                }
            }
        }
        if name == "unzip"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Tuple
            && self.world.tys.args_of(ret_ty).len() == 2
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
            && let Some(item_ty) = self.iter_item_ty(recv_ty)?
            && self.world.tys.kind(item_ty) == K::Tuple
            && self.world.tys.args_of(item_ty).len() == 2
        {
            let v1_ty = self.world.tys.arg(ret_ty, 0);
            let v2_ty = self.world.tys.arg(ret_ty, 1);
            let e1_ty = self.world.tys.arg(item_ty, 0);
            let e2_ty = self.world.tys.arg(item_ty, 1);
            if let (Some((p1, c1, l1, ve1)), Some((p2, c2, l2, ve2))) = (self.vec_field_offsets(v1_ty)?, self.vec_field_offsets(v2_ty)?)
                && ve1 == e1_ty
                && ve2 == e2_ty
            {
                let ip = self.spill(values[0].0, recv_ty)?;
                let iaddr = self.place_addr(ip, recv_ty, expr)?;
                let lay1 = self.lay(v1_ty)?;
                let lay2 = self.lay(v2_ty)?;
                let elay1 = self.lay(e1_ty)?;
                let elay2 = self.lay(e2_ty)?;
                let s1 = self.slot(lay1.size.max(1), lay1.align.max(1))?;
                let s2 = self.slot(lay2.size.max(1), lay2.align.max(1))?;
                let zero64 = self.b.iconst(Type::I64, 0);
                let one64 = self.b.iconst(Type::I64, 1);
                let d1 = self.b.iconst(Type::Ptr, elay1.align.max(1) as u128);
                let d2 = self.b.iconst(Type::Ptr, elay2.align.max(1) as u128);
                self.b.store(MemFlags::aligned(8), d1, s1, p1 as i32);
                self.b.store(MemFlags::aligned(8), zero64, s1, c1 as i32);
                self.b.store(MemFlags::aligned(8), zero64, s1, l1 as i32);
                self.b.store(MemFlags::aligned(8), d2, s2, p2 as i32);
                self.b.store(MemFlags::aligned(8), zero64, s2, c2 as i32);
                self.b.store(MemFlags::aligned(8), zero64, s2, l2 as i32);
                let item_opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
                let loop_bb = self.b.create_block();
                let push_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.jump(loop_bb, &[]);
                self.b.switch_to_block(loop_bb);
                if let Some(iv) = self.emit_iter_next(iaddr, recv_ty, item_opt_ty, expr)? {
                    let iop = self.spill(iv, item_opt_ty)?;
                    if let Some(is_some) = self.variant_test(iop, item_opt_ty, some_v)? {
                        self.b.brif(is_some, push_bb, &[], done_bb, &[]);
                        self.b.switch_to_block(push_bb);
                        let tup_p = self.project_field_any(iop, item_opt_ty, some_v, 0, expr)?;
                        let tup_a = self.place_addr(tup_p, item_ty, expr)?;
                        let (tlay, _) = self.field_layout(item_ty, expr)?;
                        let f1_a = self.ptr_add(tup_a, tlay.offsets[0]);
                        let f2_a = self.ptr_add(tup_a, tlay.offsets[1]);
                        let ev1 = self.read(Place::Mem(f1_a, None), e1_ty)?;
                        let ev2 = self.read(Place::Mem(f2_a, None), e2_ty)?;
                        if self.emit_vec_grow(s1, p1, c1, l1, e1_ty, one64)? && self.emit_vec_grow(s2, p2, c2, l2, e2_ty, one64)? {
                            let len1 = self.b.load(Type::I64, MemFlags::aligned(8), s1, l1 as i32);
                            if elay1.size > 0 {
                                let ptr1 = self.b.load(Type::Ptr, MemFlags::aligned(8), s1, p1 as i32);
                                let es1 = self.b.iconst(Type::I64, elay1.size as u128);
                                let off1 = self.b.binary(BinaryOp::Imul, len1, es1);
                                let op1 = self.b.cast(CastOp::Bitcast, Type::Ptr, off1);
                                let dst1 = self.b.binary(BinaryOp::Iadd, ptr1, op1);
                                self.store(Place::Mem(dst1, None), ev1, e1_ty)?;
                            }
                            let nlen1 = self.b.binary(BinaryOp::Iadd, len1, one64);
                            self.b.store(MemFlags::aligned(8), nlen1, s1, l1 as i32);
                            let len2 = self.b.load(Type::I64, MemFlags::aligned(8), s2, l2 as i32);
                            if elay2.size > 0 {
                                let ptr2 = self.b.load(Type::Ptr, MemFlags::aligned(8), s2, p2 as i32);
                                let es2 = self.b.iconst(Type::I64, elay2.size as u128);
                                let off2 = self.b.binary(BinaryOp::Imul, len2, es2);
                                let op2 = self.b.cast(CastOp::Bitcast, Type::Ptr, off2);
                                let dst2 = self.b.binary(BinaryOp::Iadd, ptr2, op2);
                                self.store(Place::Mem(dst2, None), ev2, e2_ty)?;
                            }
                            let nlen2 = self.b.binary(BinaryOp::Iadd, len2, one64);
                            self.b.store(MemFlags::aligned(8), nlen2, s2, l2 as i32);
                            self.b.jump(loop_bb, &[]);
                            self.b.switch_to_block(done_bb);
                            let ov1 = self.canonical_owned(s1, v1_ty)?;
                            let ov2 = self.canonical_owned(s2, v2_ty)?;
                            return self.construct(ret_ty, NONE, &[ov1, ov2]).map(Some);
                        }
                    }
                }
            }
        }
        if name == "position"
            && values.len() == 2
            && rk == K::RefMut
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty) == [Tys::USIZE]
        {
            let iter_ty = self.world.tys.inner(recv_ty);
            let pred_ty = values[1].1;
            let pred_k = self.world.tys.kind(pred_ty);
            if matches!(pred_k, K::Closure | K::FnPtr | K::FnDef)
                && let Some(item_ty) = self.iter_item_ty(iter_ty)?
                && let Some(opt_def) = self.world.prelude_def("Option", true)
                && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
                && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
            {
                let item_opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
                let iter_addr = self.scalar(values[0].0, recv_ty)?;
                let pred_place = self.spill(values[1].0, pred_ty)?;
                let idx_var = self.b.declare_var(Type::I64);
                let zero = self.b.iconst(Type::I64, 0);
                let one = self.b.iconst(Type::I64, 1);
                self.b.def_var(idx_var, zero);
                let dest = self.dest(ret_ty)?;
                let loop_bb = self.b.create_block();
                let check_bb = self.b.create_block();
                let found_bb = self.b.create_block();
                let next_bb = self.b.create_block();
                let none_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.jump(loop_bb, &[]);
                self.b.switch_to_block(loop_bb);
                if let Some(next_opt) = self.emit_iter_next(iter_addr, iter_ty, item_opt_ty, expr)? {
                    if !self.dead() {
                        let np = self.spill(next_opt, item_opt_ty)?;
                        let is_some = self
                            .variant_test(np, item_opt_ty, some_v)?
                            .ok_or(crate::Error::Unsupported("Option::Some", expr))?;
                        self.b.brif(is_some, check_bb, &[], none_bb, &[]);
                        self.b.switch_to_block(check_bb);
                        let item_p = self.project_field_any(np, item_opt_ty, some_v, 0, expr)?;
                        let item_v = self.read(item_p, item_ty)?;
                        let pred_arg = (item_v, item_ty);
                        let pred_res = match pred_k {
                            K::Closure => self.call_closure_place(pred_place, pred_ty, &[pred_arg], expr)?,
                            K::FnPtr => {
                                let fv = self.read(pred_place, pred_ty)?;
                                self.call_fn_ptr_values(fv, pred_ty, &[pred_arg], Tys::BOOL, expr)?
                            }
                            K::FnDef => {
                                let fdef = self.world.tys.a(pred_ty);
                                let fargs = self.world.tys.args_small(pred_ty);
                                if let Some(v) = self.try_lower_std_call(fdef, &[pred_arg], Tys::BOOL, expr)? {
                                    v
                                } else {
                                    let fargs_ty = self.world.tys.tuple(&fargs);
                                    let abi = self.abi_for(fdef, fargs_ty, expr)?;
                                    self.call_args(&abi, &[pred_arg], Tys::BOOL)?
                                }
                            }
                            _ => unreachable!(),
                        };
                        if !self.dead() {
                            let keep = self.scalar(pred_res, Tys::BOOL)?;
                            self.b.brif(keep, found_bb, &[], next_bb, &[]);
                            self.b.switch_to_block(next_bb);
                            let cur_i = self.b.use_var(idx_var);
                            let nxt_i = self.b.binary(BinaryOp::Iadd, cur_i, one);
                            self.b.def_var(idx_var, nxt_i);
                            self.b.jump(loop_bb, &[]);
                            self.b.switch_to_block(found_bb);
                            let cur_i = self.b.use_var(idx_var);
                            let sv = self.construct(ret_ty, some_v, &[V::Scalar(cur_i)])?;
                            if let Some(d) = dest {
                                self.store(d, sv, ret_ty)?;
                            }
                            self.b.jump(join, &[]);
                        }
                    }
                    self.b.switch_to_block(none_bb);
                    let nv = self.construct(ret_ty, none_v, &[])?;
                    if let Some(d) = dest {
                        self.store(d, nv, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(join);
                    if self.needs_drop(pred_ty)? {
                        let pa = self.place_addr(pred_place, pred_ty, expr)?;
                        self.drop_glue(pa, pred_ty, None)?;
                    }
                    return match dest {
                        Some(d) => self.read(d, ret_ty).map(Some),
                        None => Ok(Some(V::Zst)),
                    };
                }
            }
        }
        if name == "rposition"
            && values.len() == 2
            && rk == K::RefMut
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty) == [Tys::USIZE]
        {
            let iter_ty = self.world.tys.inner(recv_ty);
            let pred_ty = values[1].1;
            let pred_k = self.world.tys.kind(pred_ty);
            if matches!(pred_k, K::Closure | K::FnPtr | K::FnDef)
                && self.can_emit_iter_next_back(iter_ty)?
                && self.can_emit_iter_len(iter_ty)?
                && let Some(item_ty) = self.iter_item_ty(iter_ty)?
                && let Some(opt_def) = self.world.prelude_def("Option", true)
                && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
                && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
            {
                let item_opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
                let iter_addr = self.scalar(values[0].0, recv_ty)?;
                let pred_place = self.spill(values[1].0, pred_ty)?;
                let dest = self.dest(ret_ty)?;
                let loop_bb = self.b.create_block();
                let check_bb = self.b.create_block();
                let found_bb = self.b.create_block();
                let none_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.jump(loop_bb, &[]);
                self.b.switch_to_block(loop_bb);
                let next_opt = self
                    .emit_iter_next_back(iter_addr, iter_ty, item_opt_ty, expr)?
                    .expect("can_emit_iter_next_back verified");
                if !self.dead() {
                    let np = self.spill(next_opt, item_opt_ty)?;
                    let is_some = self
                        .variant_test(np, item_opt_ty, some_v)?
                        .ok_or(crate::Error::Unsupported("Option::Some", expr))?;
                    self.b.brif(is_some, check_bb, &[], none_bb, &[]);
                    self.b.switch_to_block(check_bb);
                    let item_p = self.project_field_any(np, item_opt_ty, some_v, 0, expr)?;
                    let item_v = self.read(item_p, item_ty)?;
                    let pred_arg = (item_v, item_ty);
                    let pred_res = match pred_k {
                        K::Closure => self.call_closure_place(pred_place, pred_ty, &[pred_arg], expr)?,
                        K::FnPtr => {
                            let fv = self.read(pred_place, pred_ty)?;
                            self.call_fn_ptr_values(fv, pred_ty, &[pred_arg], Tys::BOOL, expr)?
                        }
                        K::FnDef => {
                            let fdef = self.world.tys.a(pred_ty);
                            let fargs = self.world.tys.args_small(pred_ty);
                            if let Some(v) = self.try_lower_std_call(fdef, &[pred_arg], Tys::BOOL, expr)? {
                                v
                            } else {
                                let fargs_ty = self.world.tys.tuple(&fargs);
                                let abi = self.abi_for(fdef, fargs_ty, expr)?;
                                self.call_args(&abi, &[pred_arg], Tys::BOOL)?
                            }
                        }
                        _ => unreachable!(),
                    };
                    if !self.dead() {
                        let keep = self.scalar(pred_res, Tys::BOOL)?;
                        self.b.brif(keep, found_bb, &[], loop_bb, &[]);
                        self.b.switch_to_block(found_bb);
                        let rem = self.emit_iter_len(iter_addr, iter_ty, expr)?;
                        let sv = self.construct(ret_ty, some_v, &[V::Scalar(rem)])?;
                        if let Some(d) = dest {
                            self.store(d, sv, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                    }
                }
                self.b.switch_to_block(none_bb);
                let nv = self.construct(ret_ty, none_v, &[])?;
                if let Some(d) = dest {
                    self.store(d, nv, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(join);
                if self.needs_drop(pred_ty)? {
                    let pa = self.place_addr(pred_place, pred_ty, expr)?;
                    self.drop_glue(pa, pred_ty, None)?;
                }
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }
        let rep_pat_kind = if values.len() >= 2 {
            let pt = values[1].1;
            if pt == Tys::CHAR {
                1u8
            } else if self.world.tys.kind(pt).is_ref() && self.world.tys.inner(pt) == Tys::STR {
                2u8
            } else if self.world.tys.kind(pt).is_ref()
                && self.world.tys.kind(self.world.tys.inner(pt)).is_ref()
                && self.world.tys.inner(self.world.tys.inner(pt)) == Tys::STR
            {
                3u8
            } else if self.world.tys.kind(pt).is_ref()
                && self.world.tys.kind(self.world.tys.inner(pt)) == K::Adt
                && self.world.prelude_def("String", true) == Some(self.world.tys.a(self.world.tys.inner(pt)))
            {
                4u8
            } else {
                0u8
            }
        } else {
            0u8
        };
        if ((name == "replacen" && values.len() == 4 && values[3].1 == Tys::USIZE) || (name == "replace" && values.len() == 3))
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && rep_pat_kind != 0
            && self.world.tys.kind(values[2].1).is_ref()
            && self.world.tys.inner(values[2].1) == Tys::STR
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("String", true) == Some(self.world.tys.a(ret_ty))
            && self.alloc_import("__rust_alloc").is_some()
            && self.alloc_import("__rust_realloc").is_some()
            && let Some((vec_off, vec_ty)) = self.adt_field_by_name(ret_ty, "vec")?
            && let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(vec_ty)?
        {
            let (s_ptr, s_len) = self.pair(values[0].0, recv_ty)?;
            let (to_ptr, to_len) = self.pair(values[2].0, values[2].1)?;
            let count = if name == "replace" {
                self.b.iconst(Type::I64, usize::MAX as u128)
            } else {
                self.scalar(values[3].0, Tys::USIZE)?
            };
            let (pat_ptr, pat_len) = if rep_pat_kind == 3 {
                let paddr = self.scalar(values[1].0, values[1].1)?;
                let pp = self.b.load(Type::Ptr, MemFlags::aligned(8), paddr, 0);
                let pl = self.b.load(Type::I64, MemFlags::aligned(8), paddr, 8);
                (pp, pl)
            } else if rep_pat_kind == 4 {
                let s_inner = self.world.tys.inner(values[1].1);
                let (spo, _, slo, _) = self.vec_field_offsets(s_inner)?.expect("String vec");
                let paddr = self.scalar(values[1].0, values[1].1)?;
                let pp = self.b.load(Type::Ptr, MemFlags::aligned(8), paddr, spo as i32);
                let pl = self.b.load(Type::I64, MemFlags::aligned(8), paddr, slo as i32);
                (pp, pl)
            } else if values[1].1 == Tys::CHAR {
                let ch = self.scalar(values[1].0, Tys::CHAR)?;
                let enc_slot = self.slot(4, 1)?;
                let plen_var = self.b.declare_var(Type::I64);
                let c80 = self.b.iconst(Type::I32, 0x80);
                let c800 = self.b.iconst(Type::I32, 0x800);
                let c10000 = self.b.iconst(Type::I32, 0x10000);
                let s6 = self.b.iconst(Type::I32, 6);
                let s12 = self.b.iconst(Type::I32, 12);
                let m3f = self.b.iconst(Type::I32, 0x3f);
                let p_80 = self.b.iconst(Type::I32, 0x80);
                let lt1 = self.b.icmp(IntCC::Ult, ch, c80);
                let lt2 = self.b.icmp(IntCC::Ult, ch, c800);
                let lt3 = self.b.icmp(IntCC::Ult, ch, c10000);
                let b1_bb = self.b.create_block();
                let c2_bb = self.b.create_block();
                let b2_bb = self.b.create_block();
                let c3_bb = self.b.create_block();
                let b3_bb = self.b.create_block();
                let b4_bb = self.b.create_block();
                let enc_done = self.b.create_block();
                self.b.brif(lt1, b1_bb, &[], c2_bb, &[]);
                self.b.switch_to_block(b1_bb);
                let b0 = self.b.cast(CastOp::Trunc, Type::I8, ch);
                self.b.store(MemFlags::aligned(1), b0, enc_slot, 0);
                let one64 = self.b.iconst(Type::I64, 1);
                self.b.def_var(plen_var, one64);
                self.b.jump(enc_done, &[]);
                self.b.switch_to_block(c2_bb);
                self.b.brif(lt2, b2_bb, &[], c3_bb, &[]);
                self.b.switch_to_block(b2_bb);
                let p_c0 = self.b.iconst(Type::I32, 0xc0);
                let t0s = self.b.binary(BinaryOp::Ushr, ch, s6);
                let t0 = self.b.binary(BinaryOp::Bor, t0s, p_c0);
                let t1m = self.b.binary(BinaryOp::Band, ch, m3f);
                let t1 = self.b.binary(BinaryOp::Bor, t1m, p_80);
                let t0b = self.b.cast(CastOp::Trunc, Type::I8, t0);
                let t1b = self.b.cast(CastOp::Trunc, Type::I8, t1);
                self.b.store(MemFlags::aligned(1), t0b, enc_slot, 0);
                self.b.store(MemFlags::aligned(1), t1b, enc_slot, 1);
                let two64 = self.b.iconst(Type::I64, 2);
                self.b.def_var(plen_var, two64);
                self.b.jump(enc_done, &[]);
                self.b.switch_to_block(c3_bb);
                self.b.brif(lt3, b3_bb, &[], b4_bb, &[]);
                self.b.switch_to_block(b3_bb);
                let p_e0 = self.b.iconst(Type::I32, 0xe0);
                let u0s = self.b.binary(BinaryOp::Ushr, ch, s12);
                let u0 = self.b.binary(BinaryOp::Bor, u0s, p_e0);
                let u1s = self.b.binary(BinaryOp::Ushr, ch, s6);
                let u1m = self.b.binary(BinaryOp::Band, u1s, m3f);
                let u1 = self.b.binary(BinaryOp::Bor, u1m, p_80);
                let u2m = self.b.binary(BinaryOp::Band, ch, m3f);
                let u2 = self.b.binary(BinaryOp::Bor, u2m, p_80);
                let u0b = self.b.cast(CastOp::Trunc, Type::I8, u0);
                let u1b = self.b.cast(CastOp::Trunc, Type::I8, u1);
                let u2b = self.b.cast(CastOp::Trunc, Type::I8, u2);
                self.b.store(MemFlags::aligned(1), u0b, enc_slot, 0);
                self.b.store(MemFlags::aligned(1), u1b, enc_slot, 1);
                self.b.store(MemFlags::aligned(1), u2b, enc_slot, 2);
                let three64 = self.b.iconst(Type::I64, 3);
                self.b.def_var(plen_var, three64);
                self.b.jump(enc_done, &[]);
                self.b.switch_to_block(b4_bb);
                let s18 = self.b.iconst(Type::I32, 18);
                let p_f0 = self.b.iconst(Type::I32, 0xf0);
                let w0s = self.b.binary(BinaryOp::Ushr, ch, s18);
                let w0 = self.b.binary(BinaryOp::Bor, w0s, p_f0);
                let w1s = self.b.binary(BinaryOp::Ushr, ch, s12);
                let w1m = self.b.binary(BinaryOp::Band, w1s, m3f);
                let w1 = self.b.binary(BinaryOp::Bor, w1m, p_80);
                let w2s = self.b.binary(BinaryOp::Ushr, ch, s6);
                let w2m = self.b.binary(BinaryOp::Band, w2s, m3f);
                let w2 = self.b.binary(BinaryOp::Bor, w2m, p_80);
                let w3m = self.b.binary(BinaryOp::Band, ch, m3f);
                let w3 = self.b.binary(BinaryOp::Bor, w3m, p_80);
                let w0b = self.b.cast(CastOp::Trunc, Type::I8, w0);
                let w1b = self.b.cast(CastOp::Trunc, Type::I8, w1);
                let w2b = self.b.cast(CastOp::Trunc, Type::I8, w2);
                let w3b = self.b.cast(CastOp::Trunc, Type::I8, w3);
                self.b.store(MemFlags::aligned(1), w0b, enc_slot, 0);
                self.b.store(MemFlags::aligned(1), w1b, enc_slot, 1);
                self.b.store(MemFlags::aligned(1), w2b, enc_slot, 2);
                self.b.store(MemFlags::aligned(1), w3b, enc_slot, 3);
                let four64 = self.b.iconst(Type::I64, 4);
                self.b.def_var(plen_var, four64);
                self.b.jump(enc_done, &[]);
                self.b.switch_to_block(enc_done);
                (enc_slot, self.b.use_var(plen_var))
            } else {
                self.pair(values[1].0, values[1].1)?
            };
            let str_lay = self.lay(ret_ty)?;
            let out_slot = self.slot(str_lay.size.max(1), str_lay.align)?;
            let vptr = self.ptr_add(out_slot, vec_off);
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let dangling = self.b.iconst(Type::Ptr, 1);
            self.b.store(MemFlags::aligned(8), dangling, vptr, ptr_off as i32);
            self.b.store(MemFlags::aligned(8), zero64, vptr, cap_off as i32);
            self.b.store(MemFlags::aligned(8), zero64, vptr, len_off as i32);
            let pos_var = self.b.declare_var(Type::I64);
            let rem_var = self.b.declare_var(Type::I64);
            self.b.def_var(pos_var, zero64);
            self.b.def_var(rem_var, count);
            let hdr = self.b.create_block();
            let check_match = self.b.create_block();
            let cmp_hdr = self.b.create_block();
            let cmp_body = self.b.create_block();
            let cmp_step = self.b.create_block();
            let do_replace = self.b.create_block();
            let copy_byte = self.b.create_block();
            let done = self.b.create_block();
            let j_var = self.b.declare_var(Type::I64);
            self.b.jump(hdr, &[]);
            self.b.switch_to_block(hdr);
            let pos = self.b.use_var(pos_var);
            let more = self.b.icmp(IntCC::Ult, pos, s_len);
            self.b.brif(more, check_match, &[], done, &[]);
            self.b.switch_to_block(check_match);
            let rem = self.b.use_var(rem_var);
            let has_rem = self.b.icmp(IntCC::Ugt, rem, zero64);
            let pat_ne0 = self.b.icmp(IntCC::Ugt, pat_len, zero64);
            let end_pos = self.b.binary(BinaryOp::Iadd, pos, pat_len);
            let fits = self.b.icmp(IntCC::Ule, end_pos, s_len);
            let c1 = self.b.binary(BinaryOp::Band, has_rem, pat_ne0);
            let can_try = self.b.binary(BinaryOp::Band, c1, fits);
            self.b.def_var(j_var, zero64);
            self.b.brif(can_try, cmp_hdr, &[], copy_byte, &[]);
            self.b.switch_to_block(cmp_hdr);
            let j = self.b.use_var(j_var);
            let j_lt = self.b.icmp(IntCC::Ult, j, pat_len);
            self.b.brif(j_lt, cmp_body, &[], do_replace, &[]);
            self.b.switch_to_block(cmp_body);
            let pj = self.b.binary(BinaryOp::Iadd, pos, j);
            let pj_p = self.b.cast(CastOp::Bitcast, Type::Ptr, pj);
            let j_p = self.b.cast(CastOp::Bitcast, Type::Ptr, j);
            let spj = self.b.binary(BinaryOp::Iadd, s_ptr, pj_p);
            let ppj = self.b.binary(BinaryOp::Iadd, pat_ptr, j_p);
            let sb = self.b.load(Type::I8, MemFlags::aligned(1), spj, 0);
            let pb = self.b.load(Type::I8, MemFlags::aligned(1), ppj, 0);
            let beq = self.b.icmp(IntCC::Eq, sb, pb);
            self.b.brif(beq, cmp_step, &[], copy_byte, &[]);
            self.b.switch_to_block(cmp_step);
            let nj = self.b.binary(BinaryOp::Iadd, j, one64);
            self.b.def_var(j_var, nj);
            self.b.jump(cmp_hdr, &[]);
            self.b.switch_to_block(do_replace);
            let to_ne0 = self.b.icmp(IntCC::Ugt, to_len, zero64);
            let rep_cp = self.b.create_block();
            let rep_after = self.b.create_block();
            self.b.brif(to_ne0, rep_cp, &[], rep_after, &[]);
            self.b.switch_to_block(rep_cp);
            self.emit_vec_grow(vptr, ptr_off, cap_off, len_off, elem_ty, to_len)?;
            let buf = self.b.load(Type::Ptr, MemFlags::aligned(8), vptr, ptr_off as i32);
            let clen = self.b.load(Type::I64, MemFlags::aligned(8), vptr, len_off as i32);
            let clen_p = self.b.cast(CastOp::Bitcast, Type::Ptr, clen);
            let dst = self.b.binary(BinaryOp::Iadd, buf, clen_p);
            self.b.memcpy(dst, to_ptr, to_len);
            let nlen = self.b.binary(BinaryOp::Iadd, clen, to_len);
            self.b.store(MemFlags::aligned(8), nlen, vptr, len_off as i32);
            self.b.jump(rep_after, &[]);
            self.b.switch_to_block(rep_after);
            let npos = self.b.binary(BinaryOp::Iadd, pos, pat_len);
            let nrem = self.b.binary(BinaryOp::Isub, rem, one64);
            self.b.def_var(pos_var, npos);
            self.b.def_var(rem_var, nrem);
            self.b.jump(hdr, &[]);
            self.b.switch_to_block(copy_byte);
            self.emit_vec_grow(vptr, ptr_off, cap_off, len_off, elem_ty, one64)?;
            let buf2 = self.b.load(Type::Ptr, MemFlags::aligned(8), vptr, ptr_off as i32);
            let clen2 = self.b.load(Type::I64, MemFlags::aligned(8), vptr, len_off as i32);
            let pos_p = self.b.cast(CastOp::Bitcast, Type::Ptr, pos);
            let clen2_p = self.b.cast(CastOp::Bitcast, Type::Ptr, clen2);
            let spos = self.b.binary(BinaryOp::Iadd, s_ptr, pos_p);
            let b_val = self.b.load(Type::I8, MemFlags::aligned(1), spos, 0);
            let dst2 = self.b.binary(BinaryOp::Iadd, buf2, clen2_p);
            self.b.store(MemFlags::aligned(1), b_val, dst2, 0);
            let nlen2 = self.b.binary(BinaryOp::Iadd, clen2, one64);
            self.b.store(MemFlags::aligned(8), nlen2, vptr, len_off as i32);
            let npos2 = self.b.binary(BinaryOp::Iadd, pos, one64);
            self.b.def_var(pos_var, npos2);
            self.b.jump(hdr, &[]);
            self.b.switch_to_block(done);
            return self.canonical_owned(out_slot, ret_ty).map(Some);
        }
        if ((name == "replacen" && values.len() == 4 && values[3].1 == Tys::USIZE) || (name == "replace" && values.len() == 3))
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && rep_pat_kind == 0
            && self.world.tys.kind(values[2].1).is_ref()
            && self.world.tys.inner(values[2].1) == Tys::STR
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("String", true) == Some(self.world.tys.a(ret_ty))
            && self.alloc_import("__rust_alloc").is_some()
            && self.alloc_import("__rust_realloc").is_some()
            && let Some((vec_off, vec_ty)) = self.adt_field_by_name(ret_ty, "vec")?
            && let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(vec_ty)?
            && let Some(cpat) = self.classify_str_pattern(values[1], expr)?
            && matches!(cpat, StrPat::CharSlice(_, _) | StrPat::CharPred(_, _))
        {
            let (s_ptr, s_len) = self.pair(values[0].0, recv_ty)?;
            let (to_ptr, to_len) = self.pair(values[2].0, values[2].1)?;
            let count = if name == "replace" {
                self.b.iconst(Type::I64, usize::MAX as u128)
            } else {
                self.scalar(values[3].0, Tys::USIZE)?
            };
            let str_lay = self.lay(ret_ty)?;
            let out_slot = self.slot(str_lay.size.max(1), str_lay.align)?;
            let vptr = self.ptr_add(out_slot, vec_off);
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let dangling = self.b.iconst(Type::Ptr, 1);
            self.b.store(MemFlags::aligned(8), dangling, vptr, ptr_off as i32);
            self.b.store(MemFlags::aligned(8), zero64, vptr, cap_off as i32);
            self.b.store(MemFlags::aligned(8), zero64, vptr, len_off as i32);
            let pos_var = self.b.declare_var(Type::I64);
            let rem_var = self.b.declare_var(Type::I64);
            let w_var = self.b.declare_var(Type::I64);
            self.b.def_var(pos_var, zero64);
            self.b.def_var(rem_var, count);
            let hdr = self.b.create_block();
            let body = self.b.create_block();
            let check_pat = self.b.create_block();
            let do_replace = self.b.create_block();
            let copy_char = self.b.create_block();
            let done = self.b.create_block();
            self.b.jump(hdr, &[]);
            self.b.switch_to_block(hdr);
            let pos = self.b.use_var(pos_var);
            let more = self.b.icmp(IntCC::Ult, pos, s_len);
            self.b.brif(more, body, &[], done, &[]);
            self.b.switch_to_block(body);
            let pos_p = self.b.cast(CastOp::Bitcast, Type::Ptr, pos);
            let p0 = self.b.binary(BinaryOp::Iadd, s_ptr, pos_p);
            let (ch, w) = self.emit_decode_utf8_char(p0);
            self.b.def_var(w_var, w);
            let rem = self.b.use_var(rem_var);
            let has_rem = self.b.icmp(IntCC::Ugt, rem, zero64);
            self.b.brif(has_rem, check_pat, &[], copy_char, &[]);
            self.b.switch_to_block(check_pat);
            let m = self.emit_match_char_pat(ch, &cpat, expr)?;
            if !self.dead() {
                self.b.brif(m, do_replace, &[], copy_char, &[]);
            }
            self.b.switch_to_block(do_replace);
            let to_ne0 = self.b.icmp(IntCC::Ugt, to_len, zero64);
            let rep_cp = self.b.create_block();
            let rep_after = self.b.create_block();
            self.b.brif(to_ne0, rep_cp, &[], rep_after, &[]);
            self.b.switch_to_block(rep_cp);
            self.emit_vec_grow(vptr, ptr_off, cap_off, len_off, elem_ty, to_len)?;
            let buf = self.b.load(Type::Ptr, MemFlags::aligned(8), vptr, ptr_off as i32);
            let clen = self.b.load(Type::I64, MemFlags::aligned(8), vptr, len_off as i32);
            let clen_p = self.b.cast(CastOp::Bitcast, Type::Ptr, clen);
            let dst = self.b.binary(BinaryOp::Iadd, buf, clen_p);
            self.b.memcpy(dst, to_ptr, to_len);
            let nlen = self.b.binary(BinaryOp::Iadd, clen, to_len);
            self.b.store(MemFlags::aligned(8), nlen, vptr, len_off as i32);
            self.b.jump(rep_after, &[]);
            self.b.switch_to_block(rep_after);
            let rw = self.b.use_var(w_var);
            let rpos = self.b.use_var(pos_var);
            let npos = self.b.binary(BinaryOp::Iadd, rpos, rw);
            let rrem = self.b.use_var(rem_var);
            let nrem = self.b.binary(BinaryOp::Isub, rrem, one64);
            self.b.def_var(pos_var, npos);
            self.b.def_var(rem_var, nrem);
            self.b.jump(hdr, &[]);
            self.b.switch_to_block(copy_char);
            let cw = self.b.use_var(w_var);
            let cpos = self.b.use_var(pos_var);
            self.emit_vec_grow(vptr, ptr_off, cap_off, len_off, elem_ty, cw)?;
            let buf2 = self.b.load(Type::Ptr, MemFlags::aligned(8), vptr, ptr_off as i32);
            let clen2 = self.b.load(Type::I64, MemFlags::aligned(8), vptr, len_off as i32);
            let cpos_p = self.b.cast(CastOp::Bitcast, Type::Ptr, cpos);
            let clen2_p = self.b.cast(CastOp::Bitcast, Type::Ptr, clen2);
            let spos2 = self.b.binary(BinaryOp::Iadd, s_ptr, cpos_p);
            let dst2 = self.b.binary(BinaryOp::Iadd, buf2, clen2_p);
            self.b.memcpy(dst2, spos2, cw);
            let nlen2 = self.b.binary(BinaryOp::Iadd, clen2, cw);
            self.b.store(MemFlags::aligned(8), nlen2, vptr, len_off as i32);
            let npos2 = self.b.binary(BinaryOp::Iadd, cpos, cw);
            self.b.def_var(pos_var, npos2);
            self.b.jump(hdr, &[]);
            self.b.switch_to_block(done);
            self.emit_drop_str_pat(&cpat)?;
            return self.canonical_owned(out_slot, ret_ty).map(Some);
        }
        if name == "sum"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
            && let Some(&number) = self.world.tys.args_of(ret_ty).first()
            && self.world.tys.kind(number).is_int()
            && self.iter_item_ty(recv_ty)? == Some(ret_ty)
            && let Some(ok) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "Ok")
        {
            let ir = super::int_ir(self.world.tys.kind(number));
            let zero = self.b.iconst(ir, 0);
            let initial = self.construct(ret_ty, ok, &[V::Scalar(zero)])?;
            let result = self.spill(initial, ret_ty)?;
            let acc = self.b.declare_var(ir);
            self.b.def_var(acc, zero);
            self.emit_consume_until(values[0], ret_ty, expr, |this, item, done| {
                let place = this.spill(item, ret_ty)?;
                let add = this.b.create_block();
                let fail = this.b.create_block();
                if let Some(test) = this.variant_test(place, ret_ty, ok)? {
                    this.b.brif(test, add, &[], fail, &[]);
                } else {
                    this.b.jump(add, &[]);
                }
                this.b.switch_to_block(fail);
                this.store(result, item, ret_ty)?;
                this.b.jump(done, &[]);
                this.b.switch_to_block(add);
                let payload = this.project_field_any(place, ret_ty, ok, 0, expr)?;
                let value = this.read(payload, number)?;
                let rhs = this.scalar(value, number)?;
                let lhs = this.b.use_var(acc);
                let sum = this.arith("+", lhs, rhs, number, number, expr)?;
                this.b.def_var(acc, sum);
                let value = this.construct(ret_ty, ok, &[V::Scalar(sum)])?;
                this.store(result, value, ret_ty)
            })?;
            return self.read(result, ret_ty).map(Some);
        }
        if name == "sum"
            && values.len() == 1
            && self.world.tys.kind(ret_ty).is_int()
            && let Some(item_ty) = self.iter_item_ty(recv_ty)?
            && (item_ty == ret_ty || (self.world.tys.kind(item_ty) == K::Ref && self.world.tys.inner(item_ty) == ret_ty))
        {
            let ir = super::int_ir(self.world.tys.kind(ret_ty));
            let acc = self.b.declare_var(ir);
            let zero = self.b.iconst(ir, 0);
            self.b.def_var(acc, zero);
            self.emit_consume_iter(values[0], item_ty, expr, |this, item| {
                let value = if item_ty == ret_ty {
                    item
                } else {
                    let ptr = this.scalar(item, item_ty)?;
                    this.read(Place::Mem(ptr, None), ret_ty)?
                };
                let rhs = this.scalar(value, ret_ty)?;
                let lhs = this.b.use_var(acc);
                let sum = this.arith("+", lhs, rhs, ret_ty, ret_ty, expr)?;
                this.b.def_var(acc, sum);
                Ok(())
            })?;
            return Ok(Some(V::Scalar(self.b.use_var(acc))));
        }
        if name == "collect"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && !self.world.ext.def_src.contains_key(&self.world.tys.a(ret_ty))
            && self.world.lang_def("iterator") == Some(self.world.def_parent[def as usize])
            && let Some(from_iter) = self.world.prelude_def("FromIterator", true)
            && let Some(method) = self.world.trait_method(from_iter, "from_iter")
            && let Some(item) = self.iter_item_ty(recv_ty)?
            && let Some((implementation, args)) = self.world.resolve_trait_call(method, &[ret_ty, item, recv_ty])
            && !self.world.ext.def_src.contains_key(&implementation)
        {
            let args = self.world.tys.tuple(&args);
            let abi = self.abi_for(implementation, args, expr)?;
            return self.call_args(&abi, values, ret_ty).map(Some);
        }
        if name == "collect"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "std::path::PathBuf"
            && let Some(item_ty) = self.iter_item_ty(recv_ty)?
            && self.world.tys.kind(item_ty) == K::Ref
            && let item_inner = self.world.tys.inner(item_ty)
            && (item_inner == Tys::STR
                || (self.world.tys.kind(item_inner) == K::Adt
                    && matches!(
                        self.world.path_small(self.world.tys.a(item_inner)).as_str(),
                        "std::path::Path" | "std::ffi::os_str::OsStr"
                    )))
            && let Some((ptr_off, _, _, _)) = self.vec_field_offsets(ret_ty)?
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            let zero8 = self.b.iconst(Type::I8, 0);
            let sz = self.b.iconst(Type::I64, lay.size as u128);
            self.b.memset(slot, zero8, sz);
            let dangle = self.b.iconst(Type::Ptr, 1);
            self.b.store(MemFlags::aligned(8), dangle, slot, ptr_off as i32);
            let buf_ref = self.world.tys.reference(ret_ty, true);
            self.emit_consume_iter(values[0], item_ty, expr, |this, item| {
                this.try_lower_std_fs_path_env_method(
                    "push",
                    &[(V::Scalar(slot), buf_ref), (item, item_ty)],
                    buf_ref,
                    ret_ty,
                    Tys::UNIT,
                    expr,
                )?
                .ok_or(Error::Unsupported("PathBuf::push", expr))?;
                Ok(())
            })?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "collect"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(ret_ty)).as_str(),
                "alloc::collections::binary_heap::BinaryHeap" | "alloc::collections::BinaryHeap"
            )
            && let Some(item_ty) = self.iter_item_ty(recv_ty)?
            && self.world.tys.args_of(ret_ty).first() == Some(&item_ty)
            && (self.is_inline_total_ord(item_ty) || self.has_ord_impl(item_ty))
            && let Some(&(new_def, _)) = self.world.ext_methods(ret_ty, "new", false).first()
            && let Some(&(push_def, _)) = self.world.ext_methods(ret_ty, "push", true).first()
            && let Some(heap) = self.try_lower_iter_fmt_call(new_def, &[], ret_ty, expr)?
        {
            let place = self.spill(heap, ret_ty)?;
            let addr = self.place_addr(place, ret_ty, expr)?;
            let heap_ref = self.world.tys.reference(ret_ty, true);
            self.emit_consume_iter(values[0], item_ty, expr, |this, item| {
                let args = [(V::Scalar(addr), heap_ref), (item, item_ty)];
                this.try_lower_iter_fmt_method(push_def, &args, Tys::UNIT, expr)?
                    .ok_or(Error::Unsupported("BinaryHeap::push", expr))?;
                Ok(())
            })?;
            return self.canonical_owned(addr, ret_ty).map(Some);
        }
        if name == "collect"
            && values.len() == 1
            && ret_ty == Tys::UNIT
            && self.iter_item_ty(recv_ty)? == Some(Tys::UNIT)
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
        {
            let recv_lay = self.lay(recv_ty)?;
            let iter_addr = if recv_lay.size == 0 {
                self.slot(1, 1)?
            } else {
                let p = self.spill(values[0].0, recv_ty)?;
                self.place_addr(p, recv_ty, expr)?
            };
            let opt_ty = self.world.tys.adt(opt_def, &[Tys::UNIT]);
            let loop_bb = self.b.create_block();
            let done_bb = self.b.create_block();
            self.b.jump(loop_bb, &[]);
            self.b.switch_to_block(loop_bb);
            if let Some(next_opt) = self.emit_iter_next(iter_addr, recv_ty, opt_ty, expr)?
                && !self.dead()
            {
                let np = self.spill(next_opt, opt_ty)?;
                if let Some(is_some) = self.variant_test(np, opt_ty, some_v)? {
                    self.b.brif(is_some, loop_bb, &[], done_bb, &[]);
                } else {
                    self.b.jump(done_bb, &[]);
                }
            }
            self.b.switch_to_block(done_bb);
            if self.needs_drop(recv_ty)? {
                let pad = self.cleanup_pad()?;
                self.drop_glue(iter_addr, recv_ty, pad)?;
            }
            return Ok(Some(V::Zst));
        }
        if name == "collect"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && let Some(v) = self.try_lower_rc_arc_slice_from_iter(values[0], ret_ty, expr)?
        {
            return Ok(Some(v));
        }
        if name == "collect"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty).len() == 2
            && let Some(item_ty) = self.iter_item_ty(recv_ty)?
            && self.world.tys.kind(item_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(item_ty))
            && self.world.tys.args_of(item_ty).len() == 2
            && self.world.tys.arg(item_ty, 1) == self.world.tys.arg(ret_ty, 1)
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
        {
            let res_def = self.world.tys.a(ret_ty);
            let ok_ty = self.world.tys.arg(ret_ty, 0);
            let err_ty = self.world.tys.arg(ret_ty, 1);
            let item_ok_ty = self.world.tys.arg(item_ty, 0);
            if let (Some(ok_v), Some(err_v)) = (self.adt_variant_by_name(res_def, "Ok"), self.adt_variant_by_name(res_def, "Err"))
                && ok_ty == Tys::UNIT
                && item_ok_ty == Tys::UNIT
            {
                let recv_lay = self.lay(recv_ty)?;
                let iter_addr = if recv_lay.size == 0 {
                    self.slot(1, 1)?
                } else {
                    let p = self.spill(values[0].0, recv_ty)?;
                    self.place_addr(p, recv_ty, expr)?
                };
                let dest = self.dest(ret_ty)?;
                let opt_item_ty = self.world.tys.adt(opt_def, &[item_ty]);
                let loop_bb = self.b.create_block();
                let step_bb = self.b.create_block();
                let err_bb = self.b.create_block();
                let ok_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.jump(loop_bb, &[]);
                self.b.switch_to_block(loop_bb);
                if let Some(next_opt) = self.emit_iter_next(iter_addr, recv_ty, opt_item_ty, expr)?
                    && !self.dead()
                {
                    let np = self.spill(next_opt, opt_item_ty)?;
                    if let Some(is_some) = self.variant_test(np, opt_item_ty, some_v)? {
                        self.b.brif(is_some, step_bb, &[], ok_bb, &[]);
                        self.b.switch_to_block(step_bb);
                        let rp = self.project_field_any(np, opt_item_ty, some_v, 0, expr)?;
                        if let Some(is_ok) = self.variant_test(rp, item_ty, ok_v)? {
                            self.b.brif(is_ok, loop_bb, &[], err_bb, &[]);
                        } else {
                            self.b.jump(loop_bb, &[]);
                        }
                        self.b.switch_to_block(err_bb);
                        let ep = self.project_field_any(rp, item_ty, err_v, 0, expr)?;
                        let ev = self.read(ep, err_ty)?;
                        let er = self.construct(ret_ty, err_v, &[ev])?;
                        if let Some(d) = dest {
                            self.store(d, er, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(ok_bb);
                        let or = self.construct(ret_ty, ok_v, &[V::Zst])?;
                        if let Some(d) = dest {
                            self.store(d, or, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(join);
                        if self.needs_drop(recv_ty)? {
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(iter_addr, recv_ty, pad)?;
                        }
                        return match dest {
                            Some(d) => self.read(d, ret_ty).map(Some),
                            None => Ok(Some(V::Zst)),
                        };
                    }
                }
            }
        }
        if name == "collect"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty).len() == 1
            && let Some(item_ty) = self.iter_item_ty(recv_ty)?
            && self.world.tys.kind(item_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(item_ty))
            && self.world.tys.args_of(item_ty).len() == 1
        {
            let opt_def = self.world.tys.a(ret_ty);
            let inner_ret_ty = self.world.tys.arg(ret_ty, 0);
            let item_inner_ty = self.world.tys.arg(item_ty, 0);
            if let (Some(some_v), Some(none_v)) = (self.adt_variant_by_name(opt_def, "Some"), self.adt_variant_by_name(opt_def, "None"))
                && inner_ret_ty == Tys::UNIT
                && item_inner_ty == Tys::UNIT
            {
                let recv_lay = self.lay(recv_ty)?;
                let iter_addr = if recv_lay.size == 0 {
                    self.slot(1, 1)?
                } else {
                    let p = self.spill(values[0].0, recv_ty)?;
                    self.place_addr(p, recv_ty, expr)?
                };
                let dest = self.dest(ret_ty)?;
                let opt_item_ty = self.world.tys.adt(opt_def, &[item_ty]);
                let loop_bb = self.b.create_block();
                let step_bb = self.b.create_block();
                let none_bb = self.b.create_block();
                let some_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.jump(loop_bb, &[]);
                self.b.switch_to_block(loop_bb);
                if let Some(next_opt) = self.emit_iter_next(iter_addr, recv_ty, opt_item_ty, expr)?
                    && !self.dead()
                {
                    let np = self.spill(next_opt, opt_item_ty)?;
                    if let Some(is_some) = self.variant_test(np, opt_item_ty, some_v)? {
                        self.b.brif(is_some, step_bb, &[], some_bb, &[]);
                        self.b.switch_to_block(step_bb);
                        let ip = self.project_field_any(np, opt_item_ty, some_v, 0, expr)?;
                        if let Some(item_is_some) = self.variant_test(ip, item_ty, some_v)? {
                            self.b.brif(item_is_some, loop_bb, &[], none_bb, &[]);
                        } else {
                            self.b.jump(loop_bb, &[]);
                        }
                        self.b.switch_to_block(none_bb);
                        let nr = self.construct(ret_ty, none_v, &[])?;
                        if let Some(d) = dest {
                            self.store(d, nr, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(some_bb);
                        let sr = self.construct(ret_ty, some_v, &[V::Zst])?;
                        if let Some(d) = dest {
                            self.store(d, sr, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(join);
                        if self.needs_drop(recv_ty)? {
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(iter_addr, recv_ty, pad)?;
                        }
                        return match dest {
                            Some(d) => self.read(d, ret_ty).map(Some),
                            None => Ok(Some(V::Zst)),
                        };
                    }
                }
            }
        }
        if name == "collect"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("String", true) == Some(self.world.tys.a(ret_ty))
            && let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(ret_ty)?
            && let Some(item_ty) = self.iter_item_ty(recv_ty)?
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
            && self.alloc_import("__rust_alloc").is_some()
            && self.alloc_import("__rust_realloc").is_some()
        {
            let is_char = item_ty == Tys::CHAR;
            let is_char_ref = self.world.tys.kind(item_ty).is_ref() && self.world.tys.inner(item_ty) == Tys::CHAR;
            let is_str_ref = self.world.tys.kind(item_ty).is_ref() && self.world.tys.inner(item_ty) == Tys::STR;
            let item_str_vec =
                if self.world.tys.kind(item_ty) == K::Adt && self.world.prelude_def("String", true) == Some(self.world.tys.a(item_ty)) {
                    self.vec_field_offsets(item_ty)?
                } else {
                    None
                };
            let is_cow_str = self.is_cow_str(item_ty);
            let is_box_str = self.world.tys.kind(item_ty) == K::Adt
                && self.world.lang_def("owned_box") == Some(self.world.tys.a(item_ty))
                && self.world.tys.args_of(item_ty).first() == Some(&Tys::STR);
            if is_char || is_char_ref || is_str_ref || item_str_vec.is_some() || is_cow_str || is_box_str {
                let recv_lay = self.lay(recv_ty)?;
                let iter_addr = if recv_lay.size == 0 {
                    self.slot(1, 1)?
                } else {
                    let p = self.spill(values[0].0, recv_ty)?;
                    self.place_addr(p, recv_ty, expr)?
                };
                let s_lay = self.lay(ret_ty)?;
                let s_slot = self.slot(s_lay.size.max(1), s_lay.align)?;
                let zero = self.b.iconst(Type::I64, 0);
                let dangling = self.b.iconst(Type::Ptr, 1);
                self.b.store(MemFlags::aligned(8), dangling, s_slot, ptr_off as i32);
                self.b.store(MemFlags::aligned(8), zero, s_slot, cap_off as i32);
                self.b.store(MemFlags::aligned(8), zero, s_slot, len_off as i32);
                let opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
                let hdr = self.b.create_block();
                let body = self.b.create_block();
                let done = self.b.create_block();
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(hdr);
                let next_v = self
                    .emit_iter_next(iter_addr, recv_ty, opt_ty, expr)?
                    .expect("collect iter verified");
                if !self.dead() {
                    let next_p = self.spill(next_v, opt_ty)?;
                    let is_some = self
                        .variant_test(next_p, opt_ty, some_v)?
                        .ok_or(Error::Unsupported("Option::Some", expr))?;
                    self.b.brif(is_some, body, &[], done, &[]);
                    self.b.switch_to_block(body);
                    let pay_p = self.project_field_any(next_p, opt_ty, some_v, 0, expr)?;
                    let raw_item = self.read(pay_p, item_ty)?;
                    let (sptr, slen, drop_addr) = if is_char || is_char_ref {
                        let ch = if is_char {
                            self.scalar(raw_item, Tys::CHAR)?
                        } else {
                            let cp = self.scalar(raw_item, item_ty)?;
                            self.b.load(Type::I32, MemFlags::aligned(4), cp, 0)
                        };
                        let (bp, bl) = self.emit_encode_char_utf8(ch)?;
                        (bp, bl, None)
                    } else if is_str_ref || is_box_str {
                        let (bp, bl) = self.pair(raw_item, item_ty)?;
                        let addr = if is_box_str {
                            Some(self.place_addr(pay_p, item_ty, expr)?)
                        } else {
                            None
                        };
                        (bp, bl, addr)
                    } else if is_cow_str {
                        let (bp, bl, cow_addr) = self.emit_cow_str_parts(raw_item, item_ty, expr)?;
                        (bp, bl, Some(cow_addr))
                    } else {
                        let (sp_off, _, sl_off, _) = item_str_vec.expect("checked");
                        let sp_place = self.spill(raw_item, item_ty)?;
                        let sp_addr = self.place_addr(sp_place, item_ty, expr)?;
                        let bp = self.b.load(Type::Ptr, MemFlags::aligned(8), sp_addr, sp_off as i32);
                        let bl = self.b.load(Type::I64, MemFlags::aligned(8), sp_addr, sl_off as i32);
                        (bp, bl, Some(sp_addr))
                    };
                    let _ = self.emit_vec_grow(s_slot, ptr_off, cap_off, len_off, elem_ty, slen)?;
                    let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), s_slot, ptr_off as i32);
                    let len = self.b.load(Type::I64, MemFlags::aligned(8), s_slot, len_off as i32);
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
                    self.b.store(MemFlags::aligned(8), new_len, s_slot, len_off as i32);
                    if let Some(da) = drop_addr {
                        self.drop_glue(da, item_ty, None)?;
                    }
                    if !self.dead() {
                        self.b.jump(hdr, &[]);
                    }
                }
                self.b.switch_to_block(done);
                if self.needs_drop(recv_ty)? {
                    self.drop_glue(iter_addr, recv_ty, None)?;
                }
                return self.canonical_owned(s_slot, ret_ty).map(Some);
            }
        }
        if name == "collect"
            && values.len() == 1
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
            && let Some(item_ty) = self.iter_item_ty(recv_ty)?
            && let Some((vec_ty, branch, target)) = self.vec_collect_target(ret_ty, item_ty)
            && let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(vec_ty)?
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
            let vec_lay = self.lay(vec_ty)?;
            let vec_slot = self.slot(vec_lay.size.max(1), vec_lay.align)?;
            let dangling = self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128);
            let zero = self.b.iconst(Type::I64, 0);
            let one = self.b.iconst(Type::I64, 1);
            self.b.store(MemFlags::aligned(8), dangling, vec_slot, ptr_off as i32);
            self.b.store(MemFlags::aligned(8), zero, vec_slot, cap_off as i32);
            self.b.store(MemFlags::aligned(8), zero, vec_slot, len_off as i32);
            let opt_elem_ty = self.world.tys.adt(opt_def, &[item_ty]);
            let short_circuit = if let Some(branch) = branch {
                let dest = self.dest(ret_ty)?.ok_or(Error::Unsupported("collect vector result", expr))?;
                Some((branch, dest, self.b.create_block()))
            } else {
                None
            };
            let drop_iter = self.needs_drop(recv_ty)?;
            let finish_iter = |this: &mut Self| -> R<()> {
                if drop_iter {
                    this.temps.push(super::Owned::Temp {
                        addr: vec_slot,
                        ty: vec_ty,
                    });
                    let pad = this.cleanup_pad()?;
                    this.temps.pop();
                    this.drop_glue(iter_addr, recv_ty, pad)?;
                }
                Ok(())
            };
            let loop_bb = self.b.create_block();
            let push_bb = self.b.create_block();
            let done_bb = self.b.create_block();
            self.b.jump(loop_bb, &[]);
            self.b.switch_to_block(loop_bb);
            let depth = self.temps.len();
            self.temps.push(super::Owned::Temp {
                addr: vec_slot,
                ty: vec_ty,
            });
            if drop_iter {
                self.temps.push(super::Owned::Temp {
                    addr: iter_addr,
                    ty: recv_ty,
                });
            }
            let next_opt = self
                .emit_iter_next(iter_addr, recv_ty, opt_elem_ty, expr)?
                .ok_or(Error::Unsupported("collect iter next", expr))?;
            self.temps.truncate(depth);
            if !self.dead() {
                let opt_place = self.spill(next_opt, opt_elem_ty)?;
                let is_some = self
                    .variant_test(opt_place, opt_elem_ty, some_v)?
                    .ok_or(Error::Unsupported("Option::Some", expr))?;
                self.b.brif(is_some, push_bb, &[], done_bb, &[]);
                self.b.switch_to_block(push_bb);
                let item_p = self.project_field_any(opt_place, opt_elem_ty, some_v, 0, expr)?;
                let item_p = if let Some((branch, dest, join)) = short_circuit {
                    let present = self
                        .variant_test(item_p, item_ty, branch.success)?
                        .ok_or(Error::Unsupported("collect item", expr))?;
                    let append = self.b.create_block();
                    let failed = self.b.create_block();
                    self.b.brif(present, append, &[], failed, &[]);
                    self.b.switch_to_block(failed);
                    let failure = self.collect_failure(item_p, item_ty, branch, ret_ty, expr)?;
                    self.store(dest, failure, ret_ty)?;
                    if drop_iter
                        && let Some(error_ty) = branch.error_ty
                        && self.needs_drop(error_ty)?
                    {
                        let addr = self.place_addr(dest, ret_ty, expr)?;
                        self.temps.push(super::Owned::Temp { addr, ty: ret_ty });
                    }
                    finish_iter(self)?;
                    self.temps.truncate(depth);
                    let pad = self.cleanup_pad()?;
                    self.drop_glue(vec_slot, vec_ty, pad)?;
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(append);
                    self.project_field_any(item_p, item_ty, branch.success, 0, expr)?
                } else {
                    item_p
                };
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
            finish_iter(self)?;
            let vec = self.canonical_owned(vec_slot, vec_ty)?;
            let vec = if target == vec_ty {
                vec
            } else if self.world.lang_def("owned_box") == Some(self.world.tys.a(target)) {
                self.vec_into_boxed_slice(vec, vec_ty, expr)?
                    .ok_or(Error::Unsupported("collect boxed slice", expr))?
            } else {
                self.try_lower_rc_arc_from(vec, vec_ty, target, expr)?
                    .ok_or(Error::Unsupported("collect shared slice", expr))?
            };
            let result = if let Some((branch, dest, join)) = short_circuit {
                let success = self.construct(ret_ty, branch.success, &[vec])?;
                self.store(dest, success, ret_ty)?;
                self.b.jump(join, &[]);
                self.b.switch_to_block(join);
                self.read(dest, ret_ty)?
            } else {
                vec
            };
            return Ok(Some(result));
        }

        if name == "collect" && values.len() == 1 {
            if self.world.lang_def("iterator") == Some(self.world.def_parent[def as usize])
                && let Some(value) = self.try_user_collect(values[0], ret_ty, expr)?
            {
                return Ok(Some(value));
            }
            let btree_ret_ty = if self.btree_map_layout(ret_ty)?.is_some() {
                Some(ret_ty)
            } else if self.world.tys.kind(ret_ty) == K::Adt
                && let wrapper = self.world.tys.a(ret_ty)
                && self.world.ext_def_by_path("serde_json::map::Map") == Some(wrapper)
                && self.world.lang_def("iterator") == Some(self.world.def_parent[def as usize])
                && let Some((0, inner_bt_ty)) = self.field_offset_by_name(ret_ty, "map")?
                && self.world.def_fields[wrapper as usize].len() == 1
                && self.world.tys.kind(inner_bt_ty) == K::Adt
                && self.world.tys.args_of(inner_bt_ty).get(..2) == Some(self.world.tys.args_of(ret_ty))
                && self.lay_basic(ret_ty)? == self.lay_basic(inner_bt_ty)?
            {
                Some(inner_bt_ty)
            } else {
                None
            };
            if let Some(bt_ty) = btree_ret_ty
                && let Some(bt) = self.btree_map_layout(bt_ty)?
                && let Some(item_ty) = self.iter_item_ty(recv_ty)?
                && self.world.tys.kind(item_ty) == K::Tuple
                && self.world.tys.args_of(item_ty) == [bt.k_ty, bt.v_ty]
                && self.alloc_import("__rust_alloc").is_some()
                && {
                    let k_ref = self.world.tys.reference(bt.k_ty, false);
                    self.btree_can_cmp_key(bt.k_ty, k_ref)?
                }
                && let Some(opt_def) = self.world.prelude_def("Option", true)
                && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
                && self.adt_variant_by_name(opt_def, "None").is_some()
                && let Some(empty_map) = self.try_lower_btree_default(bt_ty, expr)?
            {
                let recv_lay = self.lay(recv_ty)?;
                let iter_addr = if recv_lay.size == 0 {
                    self.slot(1, 1)?
                } else {
                    let p = self.spill(values[0].0, recv_ty)?;
                    self.place_addr(p, recv_ty, expr)?
                };
                let map_place = self.spill(empty_map, bt_ty)?;
                let map_ptr = self.place_addr(map_place, bt_ty, expr)?;
                let opt_item_ty = self.world.tys.adt(opt_def, &[item_ty]);
                let opt_v_ty = self.world.tys.adt(opt_def, &[bt.v_ty]);
                let loop_bb = self.b.create_block();
                let ins_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.jump(loop_bb, &[]);
                self.b.switch_to_block(loop_bb);
                let next_opt = self
                    .emit_iter_next(iter_addr, recv_ty, opt_item_ty, expr)?
                    .ok_or(Error::Unsupported("collect btree map iter next", expr))?;
                if !self.dead() {
                    let opt_place = self.spill(next_opt, opt_item_ty)?;
                    let is_some = self
                        .variant_test(opt_place, opt_item_ty, some_v)?
                        .ok_or(Error::Unsupported("Option::Some", expr))?;
                    self.b.brif(is_some, ins_bb, &[], done_bb, &[]);
                    self.b.switch_to_block(ins_bb);
                    let pair_p = self.project_field_any(opt_place, opt_item_ty, some_v, 0, expr)?;
                    let kp = self.project_field_any(pair_p, item_ty, NONE, 0, expr)?;
                    let vp = self.project_field_any(pair_p, item_ty, NONE, 1, expr)?;
                    let kv = self.read(kp, bt.k_ty)?;
                    let vv = self.read(vp, bt.v_ty)?;
                    let old = self
                        .emit_btree_insert(map_ptr, &bt, kv, vv, opt_v_ty, expr)?
                        .ok_or(Error::Unsupported("collect btree map insert", expr))?;
                    if !self.dead() {
                        if self.needs_drop(opt_v_ty)? {
                            let op = self.spill(old, opt_v_ty)?;
                            let oa = self.place_addr(op, opt_v_ty, expr)?;
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(oa, opt_v_ty, pad)?;
                        }
                        if !self.dead() {
                            self.b.jump(loop_bb, &[]);
                        }
                    }
                }
                self.b.switch_to_block(done_bb);
                if self.needs_drop(recv_ty)? {
                    let pad = self.cleanup_pad()?;
                    self.drop_glue(iter_addr, recv_ty, pad)?;
                }
                return self.canonical_owned(map_ptr, ret_ty).map(Some);
            }
        }

        if name == "collect"
            && values.len() == 1
            && let Some((map_off, _, bt)) = self.btree_set_layout(ret_ty)?
            && self.iter_item_ty(recv_ty)? == Some(bt.k_ty)
            && self.alloc_import("__rust_alloc").is_some()
            && {
                let k_ref = self.world.tys.reference(bt.k_ty, false);
                self.btree_can_cmp_key(bt.k_ty, k_ref)?
            }
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
            && self.adt_variant_by_name(opt_def, "None").is_some()
            && let Some(empty_set) = self.try_lower_btree_default(ret_ty, expr)?
        {
            let recv_lay = self.lay(recv_ty)?;
            let iter_addr = if recv_lay.size == 0 {
                self.slot(1, 1)?
            } else {
                let p = self.spill(values[0].0, recv_ty)?;
                self.place_addr(p, recv_ty, expr)?
            };
            let set_place = self.spill(empty_set, ret_ty)?;
            let set_ptr = self.place_addr(set_place, ret_ty, expr)?;
            let map_ptr = self.ptr_add(set_ptr, map_off);
            let opt_k_ty = self.world.tys.adt(opt_def, &[bt.k_ty]);
            let opt_unit_ty = self.world.tys.adt(opt_def, &[Tys::UNIT]);
            let loop_bb = self.b.create_block();
            let ins_bb = self.b.create_block();
            let done_bb = self.b.create_block();
            self.b.jump(loop_bb, &[]);
            self.b.switch_to_block(loop_bb);
            let next_opt = self
                .emit_iter_next(iter_addr, recv_ty, opt_k_ty, expr)?
                .ok_or(Error::Unsupported("collect btree set iter next", expr))?;
            if !self.dead() {
                let opt_place = self.spill(next_opt, opt_k_ty)?;
                let is_some = self
                    .variant_test(opt_place, opt_k_ty, some_v)?
                    .ok_or(Error::Unsupported("Option::Some", expr))?;
                self.b.brif(is_some, ins_bb, &[], done_bb, &[]);
                self.b.switch_to_block(ins_bb);
                let kp = self.project_field_any(opt_place, opt_k_ty, some_v, 0, expr)?;
                let kv = self.read(kp, bt.k_ty)?;
                let _ = self
                    .emit_btree_insert(map_ptr, &bt, kv, V::Zst, opt_unit_ty, expr)?
                    .ok_or(Error::Unsupported("collect btree set insert", expr))?;
                if !self.dead() {
                    self.b.jump(loop_bb, &[]);
                }
            }
            self.b.switch_to_block(done_bb);
            if self.needs_drop(recv_ty)? {
                let pad = self.cleanup_pad()?;
                self.drop_glue(iter_addr, recv_ty, pad)?;
            }
            return self.canonical_owned(set_ptr, ret_ty).map(Some);
        }

        if name == "collect"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.lang_def("iterator") == Some(self.world.def_parent[def as usize])
            && !matches!(
                self.world.path_small(self.world.tys.a(ret_ty)).split("::").next(),
                Some("core" | "alloc" | "std")
            )
            && let Some(from_iter) = self.world.prelude_def("FromIterator", true)
            && let Some(method) = self.world.trait_method(from_iter, "from_iter")
        {
            let item = match self.iter_item_ty(recv_ty)? {
                Some(it) => Some(it),
                None => self
                    .concrete_iter_method(recv_ty, "core::iter::traits::iterator::Iterator", "next")
                    .map(|(_, _, it)| it)
                    .filter(|&it| !self.world.tys.has_param(it)),
            };
            if let Some(item) = item
                && let Some((implementation, args)) = self.world.resolve_trait_call(method, &[ret_ty, item, recv_ty])
            {
                let args = self.world.tys.tuple(&args);
                if !self.world.ext.def_src.contains_key(&implementation)
                    || self.world.ext_mono(implementation, args).is_some()
                    || (self.ctx.allow_cold_mono && self.world.def_node[implementation as usize] != NONE)
                {
                    let abi = self.abi_for(implementation, args, expr)?;
                    return self.call_args(&abi, values, ret_ty).map(Some);
                }
            }
        }

        if values.len() == 2
            && name == "zip"
            && let Some((a_off, b_off, idx_off, len_off, a_ty, b_ty)) = self.zip_iter_offsets(ret_ty)?
            && recv_ty == a_ty
            && let Some(ii_trait) = self
                .world
                .prelude_def("IntoIterator", true)
                .or_else(|| self.world.path_def("core::iter::traits::collect::IntoIterator"))
            && let Some(ii_method) = self.world.trait_method(ii_trait, "into_iter")
            && let Some((ii_fn, ii_list)) = self.world.resolve_trait_call(ii_method, &[values[1].1])
        {
            let ii_args = self.world.tys.tuple(&ii_list);
            let ii_ok = !self.world.ext.def_src.contains_key(&ii_fn)
                || self.world.ext_mono(ii_fn, ii_args).is_some()
                || (self.ctx.allow_cold_mono && self.world.def_node[ii_fn as usize] != NONE);
            let raw_sig = if self.world.ext.def_src.contains_key(&ii_fn) {
                self.world.ext_def_ty(ii_fn)
            } else {
                self.world.def_ty[ii_fn as usize]
            };
            let ret_ok = if !raw_sig.is_none() && raw_sig != Tys::ERROR {
                let sub = self.world.subst_ty(raw_sig, &ii_list);
                let subst_sig = self.world.normalize_deep(sub);
                self.world.tys.kind(subst_sig) == K::FnPtr && self.world.tys.args_of(subst_sig).last().copied() == Some(b_ty)
            } else {
                false
            };
            if ii_ok && ret_ok {
                let ii_abi = self.abi_for(ii_fn, ii_args, expr)?;
                let b_val = self.call_args(&ii_abi, &[values[1]], b_ty)?;
                if !self.dead() {
                    if self.tra_iter_item_ty(a_ty)?.is_some() && self.tra_iter_item_ty(b_ty)?.is_some() {
                        let lay = self.lay(ret_ty)?;
                        let slot = self.slot(lay.size.max(1), lay.align)?;
                        let a_addr = self.ptr_add(slot, a_off);
                        let b_addr = self.ptr_add(slot, b_off);
                        self.store(Place::Mem(a_addr, None), values[0].0, a_ty)?;
                        self.store(Place::Mem(b_addr, None), b_val, b_ty)?;
                        let la = self.emit_zip_tra_iter_len(a_addr, a_ty)?;
                        let lb = self.emit_zip_tra_iter_len(b_addr, b_ty)?;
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
            }
        }

        if rk == K::RefMut
            && matches!((name.as_str(), values.len()), ("read" | "write", 2) | ("flush", 1))
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.prelude_def("Box", true) == Some(self.world.tys.a(self.world.tys.inner(recv_ty)))
            && let Some(&inner) = self.world.tys.args_of(self.world.tys.inner(recv_ty)).first()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
        {
            let io_trait = if name == "read" {
                self.world
                    .path_def("std::io::Read")
                    .or_else(|| self.world.path_def("alloc::io::read::Read"))
            } else {
                self.world
                    .path_def("std::io::Write")
                    .or_else(|| self.world.path_def("core::io::write::Write"))
            };
            if let Some(method) = io_trait.and_then(|tr| self.world.trait_method(tr, &name)) {
                let addr = self.scalar(values[0].0, recv_ty)?;
                let inner_ref = self.world.tys.reference(inner, true);
                let mut forwarded = values.to_vec();
                forwarded[0] = (self.read(Place::Mem(addr, None), inner_ref)?, inner_ref);
                if self.world.tys.kind(inner) == K::Dyn {
                    return self.lower_dyn_method_call(method, Tys::UNIT, &forwarded, ret_ty, expr).map(Some);
                }
                if let Some(v) = self.try_lower_std_method(method, &forwarded, ret_ty, expr)? {
                    return Ok(Some(v));
                }
                let args = self.world.tys.tuple(&[inner]);
                let abi = self.abi_for(method, args, expr)?;
                return self.call_args(&abi, &forwarded, ret_ty).map(Some);
            }
        }
        if name == "write_fmt" && values.len() == 2 && rk == K::RefMut {
            let w_inner = self.world.tys.inner(recv_ty);
            if let Some(v) = self.try_lower_fmt_write_fmt(values[0].0, recv_ty, w_inner, values[1].0, values[1].1, ret_ty, expr)? {
                return Ok(Some(v));
            }
            if let Some(v) = self.try_lower_io_write_fmt(values[0].0, recv_ty, w_inner, values[1].0, values[1].1, ret_ty, expr)? {
                return Ok(Some(v));
            }
        }
        if name == "write_all" && values.len() == 2 && rk == K::RefMut {
            let w_inner = self.world.tys.inner(recv_ty);
            if self.world.tys.kind(values[1].1).is_ref()
                && self.world.tys.kind(self.world.tys.inner(values[1].1)) == K::Slice
                && self.world.tys.inner(self.world.tys.inner(values[1].1)) == Tys::U8
            {
                let (bptr, blen) = self.pair(values[1].0, values[1].1)?;
                if let Some(v) = self.emit_io_write_all(values[0].0, recv_ty, w_inner, bptr, blen, ret_ty, expr)? {
                    return Ok(Some(v));
                }
            }
        }
        if name == "by_ref" && values.len() == 1 && rk == K::RefMut && ret_ty == recv_ty {
            return Ok(Some(values[0].0));
        }
        if name == "deref"
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "core::mem::manually_drop::ManuallyDrop"
        {
            return Ok(Some(values[0].0));
        }
        if name == "write"
            && values.len() == 2
            && rk == K::RefMut
            && self.world.tys.kind(values[1].1).is_ref()
            && self.world.tys.kind(self.world.tys.inner(values[1].1)) == K::Slice
            && self.world.tys.inner(self.world.tys.inner(values[1].1)) == Tys::U8
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty).len() == 2
            && self.world.tys.arg(ret_ty, 0) == Tys::USIZE
        {
            let w_inner = self.world.tys.inner(recv_ty);
            if let Some(value) = self.emit_memory_write(values[0], values[1], ret_ty, false, expr)? {
                return Ok(Some(value));
            }
            if self.world.tys.kind(w_inner) == K::RefMut {
                let target = self.world.tys.inner(w_inner);
                let slot = self.scalar(values[0].0, recv_ty)?;
                let writer = self.read(Place::Mem(slot, None), w_inner)?;
                let fwd = [(writer, w_inner), values[1]];
                if self.world.tys.kind(target) == K::Dyn {
                    return self.lower_dyn_method_call(def, Tys::UNIT, &fwd, ret_ty, expr).map(Some);
                }
                if let Some(v) = self.try_lower_iter_fmt_method(def, &fwd, ret_ty, expr)? {
                    return Ok(Some(v));
                }
                if let Some((impl_fn, rargs)) = self.io_trait_impl(def, target) {
                    let abi = self.abi_for(impl_fn, rargs, expr)?;
                    return self.call_args(&abi, &fwd, ret_ty).map(Some);
                }
            }
            if self.world.tys.kind(w_inner) == K::Adt
                && matches!(
                    self.world.path_small(self.world.tys.a(w_inner)).as_str(),
                    "alloc::io::buffered::bufwriter::BufWriter" | "alloc::io::buffered::linewriter::LineWriter"
                )
                && let Some((inner_off, inner_ty)) = self.field_offset_by_name(w_inner, "inner")?
            {
                let addr = self.scalar(values[0].0, recv_ty)?;
                let ip = self.ptr_add(addr, inner_off);
                let iref = self.world.tys.reference(inner_ty, true);
                let fwd = [(V::Scalar(ip), iref), values[1]];
                if let Some(v) = self.try_lower_iter_fmt_method(def, &fwd, ret_ty, expr)? {
                    return Ok(Some(v));
                }
                if let Some((impl_fn, rargs)) = self.io_trait_impl(def, inner_ty) {
                    let abi = self.abi_for(impl_fn, rargs, expr)?;
                    return self.call_args(&abi, &fwd, ret_ty).map(Some);
                }
            }
        }
        if name == "flush"
            && values.len() == 1
            && rk == K::RefMut
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::RefMut
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
        {
            let w_inner = self.world.tys.inner(recv_ty);
            let target = self.world.tys.inner(w_inner);
            let slot = self.scalar(values[0].0, recv_ty)?;
            let writer = self.read(Place::Mem(slot, None), w_inner)?;
            let fwd = [(writer, w_inner)];
            if self.world.tys.kind(target) == K::Dyn {
                return self.lower_dyn_method_call(def, Tys::UNIT, &fwd, ret_ty, expr).map(Some);
            }
            if let Some(v) = self.try_lower_std_method(def, &fwd, ret_ty, expr)? {
                return Ok(Some(v));
            }
            if let Some((impl_fn, rargs)) = self.io_trait_impl(def, target) {
                let abi = self.abi_for(impl_fn, rargs, expr)?;
                return self.call_args(&abi, &fwd, ret_ty).map(Some);
            }
        }
        if name == "flush"
            && values.len() == 1
            && rk == K::RefMut
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && (self.world.prelude_def("Vec", true) == Some(self.world.tys.a(self.world.tys.inner(recv_ty)))
                || self
                    .world
                    .path_eq(self.world.tys.a(self.world.tys.inner(recv_ty)), "core::io::cursor::Cursor"))
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
            && let Some(ok_v) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "Ok")
        {
            return self.construct(ret_ty, ok_v, &[V::Zst]).map(Some);
        }
        if name == "flush"
            && values.len() == 1
            && rk == K::RefMut
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))).as_str(),
                "alloc::io::buffered::bufwriter::BufWriter" | "alloc::io::buffered::linewriter::LineWriter"
            )
            && let Some((inner_off, inner_ty)) = self.field_offset_by_name(self.world.tys.inner(recv_ty), "inner")?
        {
            let addr = self.scalar(values[0].0, recv_ty)?;
            let ip = self.ptr_add(addr, inner_off);
            let iref = self.world.tys.reference(inner_ty, true);
            let fwd = [(V::Scalar(ip), iref)];
            if let Some(v) = self.try_lower_std_method(def, &fwd, ret_ty, expr)? {
                return Ok(Some(v));
            }
            if let Some((impl_fn, rargs)) = self.io_trait_impl(def, inner_ty) {
                let abi = self.abi_for(impl_fn, rargs, expr)?;
                return self.call_args(&abi, &fwd, ret_ty).map(Some);
            }
        }
        if name == "is_write_vectored"
            && values.len() == 1
            && rk.is_ref()
            && ret_ty == Tys::BOOL
            && self.world.path_small(def).ends_with("Write::is_write_vectored")
        {
            return Ok(Some(V::Scalar(self.b.iconst(Type::I8, 0))));
        }
        if name == "write_vectored"
            && values.len() == 2
            && rk == K::RefMut
            && self.world.tys.kind(values[1].1).is_ref()
            && self.world.tys.kind(self.world.tys.inner(values[1].1)) == K::Slice
            && let Some(v) = self.emit_io_write_vectored(values[0], values[1], ret_ty, expr)?
        {
            return Ok(Some(v));
        }
        if name == "write_all_vectored"
            && values.len() == 2
            && rk == K::RefMut
            && self.world.tys.kind(values[1].1).is_ref()
            && self.world.tys.kind(self.world.tys.inner(values[1].1)) == K::Slice
            && let Some(v) = self.emit_io_write_all_vectored(values[0], values[1], ret_ty, expr)?
        {
            return Ok(Some(v));
        }
        if name == "chain"
            && values.len() == 2
            && self.world.tys.kind(ret_ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(ret_ty)).as_str(),
                "core::io::util::Chain" | "alloc::io::read::Chain" | "std::io::util::Chain"
            )
            && let Some((f_off, f_ty)) = self.field_offset_by_name(ret_ty, "first")?
            && let Some((s_off, s_ty)) = self.field_offset_by_name(ret_ty, "second")?
            && let Some((d_off, _)) = self.field_offset_by_name(ret_ty, "done_first")?
            && f_ty == values[0].1
            && s_ty == values[1].1
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            let f_dst = self.ptr_add(slot, f_off);
            self.store(Place::Mem(f_dst, None), values[0].0, f_ty)?;
            let s_dst = self.ptr_add(slot, s_off);
            self.store(Place::Mem(s_dst, None), values[1].0, s_ty)?;
            let zero8 = self.b.iconst(Type::I8, 0);
            self.b.store(MemFlags::aligned(1), zero8, slot, d_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "rewind"
            && values.len() == 1
            && rk == K::RefMut
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty).len() == 2
            && self.world.tys.arg(ret_ty, 0) == Tys::UNIT
            && let Some(v) = self.emit_io_rewind(values[0], ret_ty, expr)?
        {
            return Ok(Some(v));
        }
        if name == "take"
            && values.len() == 2
            && self.world.tys.kind(values[1].1) == K::U64
            && self.world.tys.kind(ret_ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(ret_ty)).as_str(),
                "core::io::util::Take" | "alloc::io::read::Take"
            )
            && let Some((inner_off, inner_ty)) = self.field_offset_by_name(ret_ty, "inner")?
            && let Some((lim_off, _)) = self.field_offset_by_name(ret_ty, "limit")?
            && inner_ty == recv_ty
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            let ip = self.ptr_add(slot, inner_off);
            self.store(Place::Mem(ip, None), values[0].0, inner_ty)?;
            if let Some((len_off, _)) = self.field_offset_by_name(ret_ty, "len")? {
                let zero = self.b.iconst(Type::I64, 0);
                self.b.store(MemFlags::aligned(8), zero, slot, len_off as i32);
            }
            let lim = self.scalar(values[1].0, values[1].1)?;
            self.b.store(MemFlags::aligned(8), lim, slot, lim_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "read"
            && values.len() == 2
            && rk == K::RefMut
            && self.world.tys.kind(values[1].1) == K::RefMut
            && self.world.tys.kind(self.world.tys.inner(values[1].1)) == K::Slice
            && self.world.tys.inner(self.world.tys.inner(values[1].1)) == Tys::U8
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty).len() == 2
            && self.world.tys.arg(ret_ty, 0) == Tys::USIZE
        {
            let receiver = self.world.tys.inner(recv_ty);
            let mut f_inner = receiver;
            let mut f_ptr = self.scalar(values[0].0, recv_ty)?;
            while self.world.tys.kind(f_inner) == K::RefMut {
                f_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), f_ptr, 0);
                f_inner = self.world.tys.inner(f_inner);
            }
            if self.world.tys.kind(f_inner) == K::Ref
                && self.world.tys.inner(f_inner) == self.world.tys.inner(values[1].1)
                && let Some(tr) = self
                    .world
                    .path_def("std::io::Read")
                    .or_else(|| self.world.path_def("alloc::io::read::Read"))
                && let Some(method) = self.world.trait_method(tr, "read")
                && (def == method
                    || self
                        .world
                        .resolve_trait_call(method, &[receiver])
                        .is_some_and(|(resolved, _)| resolved == def))
                && let Some(ok) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "Ok")
            {
                let reader = Place::Mem(f_ptr, None);
                let source = self.read(reader, f_inner)?;
                let (src, len) = self.pair(source, f_inner)?;
                let (dst, capacity) = self.pair(values[1].0, values[1].1)?;
                let short = self.b.icmp(IntCC::Ult, len, capacity);
                let count = self.b.select(short, len, capacity);
                self.b.memcpy(dst, src, count);
                let offset = self.b.cast(CastOp::Bitcast, Type::Ptr, count);
                let next = self.b.binary(BinaryOp::Iadd, src, offset);
                let remaining = self.b.binary(BinaryOp::Isub, len, count);
                self.store(reader, V::Pair(next, remaining), f_inner)?;
                return self.construct(ret_ty, ok, &[V::Scalar(count)]).map(Some);
            }
            while self.world.tys.kind(f_inner).is_ref() {
                f_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), f_ptr, 0);
                f_inner = self.world.tys.inner(f_inner);
            }
            if self.world.tys.kind(f_inner) == K::Adt
                && self.world.path_eq(self.world.tys.a(f_inner), "core::io::cursor::Cursor")
                && let Some((inner_off, inner_ty)) = self.field_offset_by_name(f_inner, "inner")?
                && let Some((pos_off, pos_ty)) = self.field_offset_by_name(f_inner, "pos")?
                && self.world.tys.kind(pos_ty) == K::U64
                && let Some(ok) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "Ok")
                && let Some(as_ref) = self
                    .world
                    .path_def("core::convert::AsRef")
                    .and_then(|tr| self.world.trait_method(tr, "as_ref"))
            {
                let bytes = self.world.tys.slice(Tys::U8);
                let slice = self.world.tys.reference(bytes, false);
                let inner_ref = self.world.tys.reference(inner_ty, false);
                let data = self.ptr_add(f_ptr, inner_off);
                let args = [(V::Scalar(data), inner_ref)];
                let source = if let Some((method, params)) = self.world.resolve_trait_call(as_ref, &[inner_ty, bytes])
                    && let params = self.world.tys.tuple(&params)
                    && (!self.world.ext.def_src.contains_key(&method)
                        || (self.ctx.allow_cold_mono && self.world.def_node[method as usize] != NONE)
                        || self.world.ext_mono(method, params).is_some())
                {
                    let abi = self.abi_for(method, params, expr)?;
                    self.call_args(&abi, &args, slice)?
                } else if let Some(source) = self.try_lower_std_method(as_ref, &args, slice, expr)? {
                    source
                } else {
                    return Ok(None);
                };
                let (src, len) = self.pair(source, slice)?;
                let (dst, capacity) = self.pair(values[1].0, values[1].1)?;
                let pos = self.b.load(Type::I64, MemFlags::aligned(8), f_ptr, pos_off as i32);
                let in_range = self.b.icmp(IntCC::Ult, pos, len);
                let start = self.b.select(in_range, pos, len);
                let available = self.b.binary(BinaryOp::Isub, len, start);
                let short = self.b.icmp(IntCC::Ult, available, capacity);
                let count = self.b.select(short, available, capacity);
                let offset = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
                let from = self.b.binary(BinaryOp::Iadd, src, offset);
                self.b.memcpy(dst, from, count);
                let next = self.b.binary(BinaryOp::Iadd, pos, count);
                self.b.store(MemFlags::aligned(8), next, f_ptr, pos_off as i32);
                return self.construct(ret_ty, ok, &[V::Scalar(count)]).map(Some);
            }
            if self.world.tys.kind(f_inner) == K::Adt
                && matches!(
                    self.world.path_small(self.world.tys.a(f_inner)).as_str(),
                    "std::fs::File"
                        | "std::io::pipe::PipeReader"
                        | "std::net::tcp::TcpStream"
                        | "std::os::unix::net::stream::UnixStream"
                        | "std::process::ChildStdout"
                        | "std::process::ChildStderr"
                        | "std::io::stdio::StdinLock"
                        | "std::io::stdio::Stdin"
                )
                && (matches!(
                    self.world.path_small(self.world.tys.a(f_inner)).as_str(),
                    "std::io::stdio::StdinLock" | "std::io::stdio::Stdin"
                ) || self.lay(f_inner)?.size == 4)
            {
                let is_stdin = matches!(
                    self.world.path_small(self.world.tys.a(f_inner)).as_str(),
                    "std::io::stdio::StdinLock" | "std::io::stdio::Stdin"
                );
                let res_def = self.world.tys.a(ret_ty);
                let err_ty = self.world.tys.arg(ret_ty, 1);
                if let (Some(ok_v), Some(err_v)) = (self.adt_variant_by_name(res_def, "Ok"), self.adt_variant_by_name(res_def, "Err")) {
                    let fd = if is_stdin {
                        self.b.iconst(Type::I32, 0)
                    } else {
                        self.b.load(Type::I32, MemFlags::aligned(4), f_ptr, 0)
                    };
                    let (bptr, blen) = self.pair(values[1].0, values[1].1)?;
                    let read_fn = self.ctx.get_or_declare_func(
                        self.module,
                        "read",
                        Signature::new(&[Type::I32, Type::Ptr, Type::I64], &[Type::I64]),
                        Linkage::Import,
                        Visibility::Default,
                    );
                    let rc = self.b.call(read_fn, &[fd, bptr, blen], &[Type::I64])[0];
                    let z64 = self.b.iconst(Type::I64, 0);
                    let is_err = self.b.icmp(IntCC::Slt, rc, z64);
                    let dest = self.dest(ret_ty)?;
                    let ok_bb = self.b.create_block();
                    let err_bb = self.b.create_block();
                    let join_bb = self.b.create_block();
                    self.b.brif(is_err, err_bb, &[], ok_bb, &[]);
                    self.b.switch_to_block(ok_bb);
                    let ov = self.construct(ret_ty, ok_v, &[V::Scalar(rc)])?;
                    if let Some(d) = dest {
                        self.store(d, ov, ret_ty)?;
                    }
                    self.b.jump(join_bb, &[]);
                    self.b.switch_to_block(err_bb);
                    if let Some(ev) = self.emit_last_os_error(err_ty, expr)? {
                        let er = self.construct(ret_ty, err_v, &[ev])?;
                        if let Some(d) = dest {
                            self.store(d, er, ret_ty)?;
                        }
                    }
                    self.b.jump(join_bb, &[]);
                    self.b.switch_to_block(join_bb);
                    return match dest {
                        Some(d) => self.read(d, ret_ty).map(Some),
                        None => Ok(Some(V::Zst)),
                    };
                }
            }
        }
        if name == "read_vectored"
            && let [reader, buffers] = values
            && rk == K::RefMut
            && let shared = self.world.tys.inner(recv_ty)
            && self.world.tys.kind(shared) == K::Ref
            && let file = self.world.tys.inner(shared)
            && self.world.tys.kind(file) == K::Adt
            && self.world.path_eq(self.world.tys.a(file), "std::fs::File")
            && let Some((offset, sys_file)) = self.adt_field_by_name(file, "inner")?
            && let Some(&(read, _)) = self.world.ext_methods(sys_file, "read_vectored", true).first()
        {
            let file_ref = self.scalar(reader.0, reader.1)?;
            let addr = self.b.load(Type::Ptr, MemFlags::aligned(8), file_ref, 0);
            let inner = self.ptr_add(addr, offset);
            let inner_ref = self.world.tys.reference(sys_file, false);
            return self.call_std_non_generic_fn(read, &[(V::Scalar(inner), inner_ref), *buffers], ret_ty, expr);
        }
        if rk.is_ref() && name == "is_read_vectored" && values.len() == 1 && ret_ty == Tys::BOOL {
            return Ok(Some(V::Scalar(self.b.iconst(Type::I8, 0))));
        }
        if rk == K::RefMut
            && matches!(name.as_str(), "read_vectored" | "read_buf" | "read_buf_exact")
            && values.len() == 2
            && self.can_emit_io_read_chunk(recv_ty)?
        {
            match name.as_str() {
                "read_vectored" => return self.emit_reader_vectored(values[0], values[1], ret_ty, expr).map(Some),
                "read_buf" | "read_buf_exact" => {
                    return self
                        .emit_reader_cursor(values[0], values[1], name == "read_buf_exact", ret_ty, expr)
                        .map(Some);
                }
                _ => {}
            }
        }
        if rk.is_ref()
            && matches!(name.as_str(), "has_data_left" | "skip_until")
            && self.buf_reader_offsets(self.world.tys.inner(recv_ty))?.is_some()
            && self.can_emit_io_read_chunk(recv_ty)?
        {
            match (name.as_str(), values) {
                ("has_data_left", [recv]) => return self.emit_buf_reader(*recv, None, ret_ty, expr).map(Some),
                ("skip_until", [recv, (delim, Tys::U8)]) => {
                    let delim = self.scalar(*delim, Tys::U8)?;
                    return self.emit_read_until_impl(*recv, delim, None, ret_ty, expr);
                }
                _ => {}
            }
        }
        if rk == K::RefMut
            && matches!(name.as_str(), "fill_buf" | "consume")
            && let reader = self.world.tys.inner(recv_ty)
            && self.world.tys.kind(reader) == K::Ref
            && let slice = self.world.tys.inner(reader)
            && self.world.tys.kind(slice) == K::Slice
            && self.world.tys.inner(slice) == Tys::U8
        {
            let addr = self.scalar(values[0].0, recv_ty)?;
            let place = Place::Mem(addr, None);
            let bytes = self.read(place, reader)?;
            if name == "fill_buf"
                && values.len() == 1
                && self.world.tys.kind(ret_ty) == K::Adt
                && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
                && self.world.tys.args_of(ret_ty).first() == Some(&reader)
            {
                let ok = self
                    .adt_variant_by_name(self.world.tys.a(ret_ty), "Ok")
                    .ok_or(Error::Unsupported("read result", expr))?;
                return self.construct(ret_ty, ok, &[bytes]).map(Some);
            }
            if name == "consume" && values.len() == 2 && values[1].1 == Tys::USIZE && ret_ty == Tys::UNIT {
                let (ptr, len) = self.pair(bytes, reader)?;
                let amount = self.scalar(values[1].0, Tys::USIZE)?;
                let valid = self.b.icmp(IntCC::Ule, amount, len);
                let good = self.b.create_block();
                let bad = self.b.create_block();
                self.b.brif(valid, good, &[], bad, &[]);
                self.b.switch_to_block(bad);
                self.b.set_cold(bad);
                self.panic_bounds_check_call(amount, len, expr)?;
                self.b.switch_to_block(good);
                let offset = self.b.cast(CastOp::Bitcast, Type::Ptr, amount);
                let start = self.b.binary(BinaryOp::Iadd, ptr, offset);
                let remaining = self.b.binary(BinaryOp::Isub, len, amount);
                self.store(place, V::Pair(start, remaining), reader)?;
                return Ok(Some(V::Zst));
            }
        }
        if name == "fill_buf"
            && values.len() == 1
            && rk == K::RefMut
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty).len() == 2
            && self.world.tys.kind(self.world.tys.arg(ret_ty, 0)) == K::Ref
            && self.world.tys.kind(self.world.tys.inner(self.world.tys.arg(ret_ty, 0))) == K::Slice
            && self.world.tys.inner(self.world.tys.inner(self.world.tys.arg(ret_ty, 0))) == Tys::U8
            && self.buf_reader_offsets(self.world.tys.inner(recv_ty))?.is_some()
            && self.can_emit_io_read_chunk(recv_ty)?
        {
            return self.emit_buf_reader(values[0], None, ret_ty, expr).map(Some);
        }
        if name == "consume"
            && values.len() == 2
            && rk == K::RefMut
            && let lock = self.world.tys.inner(recv_ty)
            && self.world.tys.kind(lock) == K::Adt
            && self.world.path_eq(self.world.tys.a(lock), "std::io::stdio::StdinLock")
            && let Some((off, guard)) = self.field_offset_by_name(lock, "inner")?
            && let Some(&reader) = self.world.tys.args_of(guard).last()
            && self.buf_reader_offsets(reader)?.is_some()
        {
            let addr = self.scalar(values[0].0, recv_ty)?;
            let guard_addr = self.ptr_add(addr, off);
            if let Some(ptr) = self.try_inline_sync_guard_deref(guard_addr, guard, reader)? {
                let borrow = self.world.tys.reference(reader, true);
                return self.try_lower_iter_fmt_method(def, &[(ptr, borrow), values[1]], ret_ty, expr);
            }
        }
        if name == "consume"
            && values.len() == 2
            && rk == K::RefMut
            && values[1].1 == Tys::USIZE
            && ret_ty == Tys::UNIT
            && let Some((_, pos_off, filled_off, _, _)) = self.buf_reader_offsets(self.world.tys.inner(recv_ty))?
        {
            let addr = self.scalar(values[0].0, recv_ty)?;
            let pos = self.b.load(Type::I64, MemFlags::aligned(8), addr, pos_off as i32);
            let filled = self.b.load(Type::I64, MemFlags::aligned(8), addr, filled_off as i32);
            let amount = self.scalar(values[1].0, Tys::USIZE)?;
            let available = self.b.binary(BinaryOp::Isub, filled, pos);
            let within = self.b.icmp(IntCC::Ule, amount, available);
            let next = self.b.binary(BinaryOp::Iadd, pos, amount);
            let end = self.b.select(within, next, filled);
            self.b.store(MemFlags::aligned(8), end, addr, pos_off as i32);
            return Ok(Some(V::Zst));
        }
        if name == "buffer"
            && values.len() == 1
            && rk == K::Ref
            && self.world.tys.kind(ret_ty) == K::Ref
            && self.world.tys.kind(self.world.tys.inner(ret_ty)) == K::Slice
            && self.world.tys.inner(self.world.tys.inner(ret_ty)) == Tys::U8
            && let Some((box_off, pos_off, filled_off, _, _)) = self.buf_reader_offsets(self.world.tys.inner(recv_ty))?
        {
            let addr = self.scalar(values[0].0, recv_ty)?;
            let data = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, box_off as i32);
            let pos = self.b.load(Type::I64, MemFlags::aligned(8), addr, pos_off as i32);
            let filled = self.b.load(Type::I64, MemFlags::aligned(8), addr, filled_off as i32);
            let offset = self.b.cast(CastOp::Bitcast, Type::Ptr, pos);
            let start = self.b.binary(BinaryOp::Iadd, data, offset);
            let len = self.b.binary(BinaryOp::Isub, filled, pos);
            return Ok(Some(V::Pair(start, len)));
        }
        if name == "into_inner"
            && values.len() == 1
            && rk == K::Adt
            && self.world.path_small(self.world.tys.a(recv_ty)) == "alloc::io::buffered::bufreader::BufReader"
            && let Some((inner_off, inner_ty)) = self.field_offset_by_name(recv_ty, "inner")?
            && inner_ty == ret_ty
            && let Some((buf_off, buf_ty)) = self.field_offset_by_name(recv_ty, "buf")?
        {
            let reader = self.spill(values[0].0, recv_ty)?;
            let addr = self.place_addr(reader, recv_ty, expr)?;
            let inner = self.ptr_add(addr, inner_off);
            let value = self.read(Place::Mem(inner, None), inner_ty)?;
            let buf = self.ptr_add(addr, buf_off);
            let pad = self.cleanup_pad()?;
            self.drop_glue(buf, buf_ty, pad)?;
            return Ok(Some(value));
        }
        if name == "read"
            && values.len() == 2
            && rk == K::RefMut
            && self.world.tys.kind(values[1].1) == K::RefMut
            && self.world.tys.kind(self.world.tys.inner(values[1].1)) == K::Slice
            && self.world.tys.inner(self.world.tys.inner(values[1].1)) == Tys::U8
            && {
                let r_in = self.world.tys.inner(recv_ty);
                self.buf_reader_offsets(r_in)?.is_some()
                    || self.world.tys.kind(r_in) == K::RefMut
                    || (self.world.tys.kind(r_in) == K::Adt
                        && matches!(
                            self.world.path_small(self.world.tys.a(r_in)).as_str(),
                            "core::io::util::Chain"
                                | "alloc::io::read::Chain"
                                | "std::io::util::Chain"
                                | "core::io::util::Take"
                                | "alloc::io::read::Take"
                        ))
            }
            && self.can_emit_io_read_chunk(recv_ty)?
        {
            let (bptr, blen) = self.pair(values[1].0, values[1].1)?;
            if let Some(v) = self.emit_io_read_chunk(values[0].0, recv_ty, bptr, blen, ret_ty, expr)? {
                return Ok(Some(v));
            }
        }
        if name == "read_to_end"
            && values.len() == 2
            && rk == K::RefMut
            && self.world.tys.kind(values[1].1) == K::RefMut
            && self.world.tys.kind(self.world.tys.inner(values[1].1)) == K::Adt
            && self.world.prelude_def("Vec", true) == Some(self.world.tys.a(self.world.tys.inner(values[1].1)))
            && let Some(v) = self.emit_io_read_to_string(values[0], values[1], ret_ty, expr)?
        {
            return Ok(Some(v));
        }
        if name == "read_until"
            && values.len() == 3
            && rk == K::RefMut
            && values[1].1 == Tys::U8
            && self.world.tys.kind(values[2].1) == K::RefMut
            && self.world.tys.kind(self.world.tys.inner(values[2].1)) == K::Adt
            && self.world.prelude_def("Vec", true) == Some(self.world.tys.a(self.world.tys.inner(values[2].1)))
        {
            let delim = self.scalar(values[1].0, Tys::U8)?;
            if let Some(v) = self.emit_io_read_until(values[0], delim, values[2], ret_ty, expr)? {
                return Ok(Some(v));
            }
        }
        if name == "read_line"
            && values.len() == 2
            && rk == K::RefMut
            && self.world.tys.kind(values[1].1) == K::RefMut
            && self.world.tys.kind(self.world.tys.inner(values[1].1)) == K::Adt
            && self.world.name(self.world.tys.a(self.world.tys.inner(values[1].1))) == "String"
            && let Some(v) = self.emit_io_read_text(values[0], values[1], true, ret_ty, expr)?
        {
            return Ok(Some(v));
        }
        if name == "lines"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "alloc::io::util::Lines"
            && let Some((buf_off, buf_ty)) = self.field_offset_by_name(ret_ty, "buf")?
            && buf_ty == recv_ty
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            let dst = self.ptr_add(slot, buf_off);
            self.store(Place::Mem(dst, None), values[0].0, buf_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "split"
            && values.len() == 2
            && values[1].1 == Tys::U8
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "alloc::io::util::Split"
            && let Some((buf_off, buf_ty)) = self.field_offset_by_name(ret_ty, "buf")?
            && let Some((delim_off, _)) = self.field_offset_by_name(ret_ty, "delim")?
            && buf_ty == recv_ty
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            let dst = self.ptr_add(slot, buf_off);
            self.store(Place::Mem(dst, None), values[0].0, buf_ty)?;
            let dv = self.scalar(values[1].0, Tys::U8)?;
            self.b.store(MemFlags::aligned(1), dv, slot, delim_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "read_to_string"
            && values.len() == 1
            && matches!(
                self.world.path_small(def).as_str(),
                "alloc::io::read::read_to_string" | "std::io::read_to_string"
            )
        {
            return self.read_owned_string(values[0], ret_ty, expr);
        }
        if name == "read_to_string"
            && values.len() == 2
            && rk == K::RefMut
            && self.world.tys.kind(values[1].1) == K::RefMut
            && self.world.tys.kind(self.world.tys.inner(values[1].1)) == K::Adt
            && self.world.name(self.world.tys.a(self.world.tys.inner(values[1].1))) == "String"
            && let Some(v) = self.emit_io_read_text(values[0], values[1], false, ret_ty, expr)?
        {
            return Ok(Some(v));
        }
        if name == "read_exact"
            && values.len() == 2
            && rk == K::RefMut
            && self.world.tys.kind(values[1].1) == K::RefMut
            && self.world.tys.kind(self.world.tys.inner(values[1].1)) == K::Slice
            && self.world.tys.inner(self.world.tys.inner(values[1].1)) == Tys::U8
            && let Some(v) = self.emit_io_read_exact(values[0], values[1], None, ret_ty, expr)?
        {
            return Ok(Some(v));
        }
        if name == "rfind"
            && values.len() == 2
            && rk == K::RefMut
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty).len() == 1
        {
            let iter_ty = self.world.tys.inner(recv_ty);
            if let Some(item_ty) = self.iter_item_ty(iter_ty)?
                && item_ty == self.world.tys.arg(ret_ty, 0)
                && self.can_emit_iter_next_back(iter_ty)?
                && let Some(opt_def) = self.world.prelude_def("Option", true)
                && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
                && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
            {
                let iter_addr = self.scalar(values[0].0, recv_ty)?;
                let pred_ty = values[1].1;
                let pred_val = values[1].0;
                let item_ref_ty = self.world.tys.reference(item_ty, false);
                let dest = self.dest(ret_ty)?;
                let hdr = self.b.create_block();
                let body = self.b.create_block();
                let found_bb = self.b.create_block();
                let cont_bb = self.b.create_block();
                let none_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(hdr);
                if let Some(nv) = self.emit_iter_next_back(iter_addr, iter_ty, ret_ty, expr)? {
                    if !self.dead() {
                        let np = self.spill(nv, ret_ty)?;
                        let is_some = self
                            .variant_test(np, ret_ty, some_v)?
                            .ok_or(Error::Unsupported("Option::Some", expr))?;
                        self.b.brif(is_some, body, &[], none_bb, &[]);
                        self.b.switch_to_block(body);
                        let pay_p = self.project_field_any(np, ret_ty, some_v, 0, expr)?;
                        let pay_a = self.place_addr(pay_p, item_ty, expr)?;
                        let hit = self.call_callable_val(pred_val, pred_ty, &[(V::Scalar(pay_a), item_ref_ty)], Tys::BOOL, expr)?;
                        if !self.dead() {
                            let hit_s = self.scalar(hit, Tys::BOOL)?;
                            self.b.brif(hit_s, found_bb, &[], cont_bb, &[]);
                            self.b.switch_to_block(found_bb);
                            let item_v = self.read(Place::Mem(pay_a, None), item_ty)?;
                            let sv = self.construct(ret_ty, some_v, &[item_v])?;
                            if let Some(d) = dest {
                                self.store(d, sv, ret_ty)?;
                            }
                            self.b.jump(join, &[]);
                            self.b.switch_to_block(cont_bb);
                            if self.needs_drop(item_ty)? {
                                self.drop_glue(pay_a, item_ty, None)?;
                            }
                            if !self.dead() {
                                self.b.jump(hdr, &[]);
                            }
                        }
                    }
                    self.b.switch_to_block(none_bb);
                    let nv_out = self.construct(ret_ty, none_v, &[])?;
                    if let Some(d) = dest {
                        self.store(d, nv_out, ret_ty)?;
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
        if name == "last"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty).len() == 1
            && let Some(item_ty) = self.iter_item_ty(recv_ty)?
            && item_ty == self.world.tys.arg(ret_ty, 0)
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
            && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
        {
            let recv_lay = self.lay(recv_ty)?;
            let iter_addr = if recv_lay.size == 0 {
                self.slot(1, 1)?
            } else {
                let p = self.spill(values[0].0, recv_ty)?;
                self.place_addr(p, recv_ty, expr)?
            };
            let dest = self.dest(ret_ty)?;
            let init_none = self.construct(ret_ty, none_v, &[])?;
            if let Some(d) = dest {
                self.store(d, init_none, ret_ty)?;
            }
            let hdr = self.b.create_block();
            let body = self.b.create_block();
            let done = self.b.create_block();
            self.b.jump(hdr, &[]);
            self.b.switch_to_block(hdr);
            if let Some(nv) = self.emit_iter_next(iter_addr, recv_ty, ret_ty, expr)? {
                if !self.dead() {
                    let np = self.spill(nv, ret_ty)?;
                    let is_some = self
                        .variant_test(np, ret_ty, some_v)?
                        .ok_or(Error::Unsupported("Option::Some", expr))?;
                    self.b.brif(is_some, body, &[], done, &[]);
                    self.b.switch_to_block(body);
                    if let Some(d) = dest {
                        if self.needs_drop(ret_ty)? {
                            let da = self.place_addr(d, ret_ty, expr)?;
                            self.drop_glue(da, ret_ty, None)?;
                        }
                        if !self.dead() {
                            let cur = self.read(np, ret_ty)?;
                            self.store(d, cur, ret_ty)?;
                        }
                    }
                    if !self.dead() {
                        self.b.jump(hdr, &[]);
                    }
                }
                self.b.switch_to_block(done);
                if self.needs_drop(recv_ty)? {
                    self.drop_glue(iter_addr, recv_ty, None)?;
                }
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }
        if name == "count"
            && values.len() == 1
            && ret_ty == Tys::USIZE
            && let Some(item_ty) = self.iter_item_ty(recv_ty)?
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
        {
            let recv_lay = self.lay(recv_ty)?;
            let iter_addr = if recv_lay.size == 0 {
                self.slot(1, 1)?
            } else {
                let p = self.spill(values[0].0, recv_ty)?;
                self.place_addr(p, recv_ty, expr)?
            };
            let opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
            let cnt_var = self.b.declare_var(Type::I64);
            let zero = self.b.iconst(Type::I64, 0);
            let one = self.b.iconst(Type::I64, 1);
            self.b.def_var(cnt_var, zero);
            let hdr = self.b.create_block();
            let body = self.b.create_block();
            let done = self.b.create_block();
            self.b.jump(hdr, &[]);
            self.b.switch_to_block(hdr);
            if let Some(nv) = self.emit_iter_next(iter_addr, recv_ty, opt_ty, expr)? {
                if !self.dead() {
                    let np = self.spill(nv, opt_ty)?;
                    let is_some = self
                        .variant_test(np, opt_ty, some_v)?
                        .ok_or(Error::Unsupported("Option::Some", expr))?;
                    self.b.brif(is_some, body, &[], done, &[]);
                    self.b.switch_to_block(body);
                    if self.needs_drop(item_ty)? {
                        let pay_p = self.project_field_any(np, opt_ty, some_v, 0, expr)?;
                        let pay_a = self.place_addr(pay_p, item_ty, expr)?;
                        self.drop_glue(pay_a, item_ty, None)?;
                    }
                    if !self.dead() {
                        let cur = self.b.use_var(cnt_var);
                        let nxt = self.b.binary(BinaryOp::Iadd, cur, one);
                        self.b.def_var(cnt_var, nxt);
                        self.b.jump(hdr, &[]);
                    }
                }
                self.b.switch_to_block(done);
                if self.needs_drop(recv_ty)? {
                    self.drop_glue(iter_addr, recv_ty, None)?;
                }
                return Ok(Some(V::Scalar(self.b.use_var(cnt_var))));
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
                    && name == "splice"
                    && values.len() == 3
                    && let Some(sp) = self.splice_iter_offsets(ret_ty)?
                    && sp.drain.elem_ty == elem_ty
                    && let Some((s_ptr_off, s_end_off, _, _)) = self.slice_iter_offsets(sp.drain.iter_ty)?
                {
                    let rep_val = if values[2].1 == sp.replace_ty {
                        Some(values[2].0)
                    } else {
                        self.try_lower_into_iter_val(values[2].0, values[2].1, sp.replace_ty)?
                    };
                    if let Some(rep_iter) = rep_val {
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
                        self.emit_panic_msg(None, "splice range out of bounds", expr)?;
                        self.b.switch_to_block(ok_bb);

                        let d = &sp.drain;
                        let vec_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                        let elem_lay = self.lay(elem_ty)?;
                        let slice_len = self.b.binary(BinaryOp::Isub, hi, lo);
                        let (it_ptr, it_end) = if elem_lay.size == 0 {
                            let end_p = self.b.cast(CastOp::Bitcast, Type::Ptr, slice_len);
                            (vec_ptr, end_p)
                        } else {
                            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                            let s_off = self.b.binary(BinaryOp::Imul, lo, es);
                            let s_p = self.b.cast(CastOp::Bitcast, Type::Ptr, s_off);
                            let ip = self.b.binary(BinaryOp::Iadd, vec_ptr, s_p);
                            let e_off = self.b.binary(BinaryOp::Imul, hi, es);
                            let e_p = self.b.cast(CastOp::Bitcast, Type::Ptr, e_off);
                            let ie = self.b.binary(BinaryOp::Iadd, vec_ptr, e_p);
                            (ip, ie)
                        };
                        let tail_len = self.b.binary(BinaryOp::Isub, len, hi);
                        self.b.store(MemFlags::aligned(8), lo, addr, len_off as i32);
                        let lay = self.lay(ret_ty)?;
                        let slot = self.slot(lay.size, lay.align)?;
                        let drain_addr = self.ptr_add(slot, sp.drain_off);
                        let iter_addr = self.ptr_add(drain_addr, d.iter_off);
                        self.b.store(MemFlags::aligned(8), it_ptr, iter_addr, s_ptr_off as i32);
                        self.b.store(MemFlags::aligned(8), it_end, iter_addr, s_end_off as i32);
                        self.b.store(MemFlags::aligned(8), hi, drain_addr, d.tail_start_off as i32);
                        self.b.store(MemFlags::aligned(8), tail_len, drain_addr, d.tail_len_off as i32);
                        self.b.store(MemFlags::aligned(8), addr, drain_addr, d.vec_off as i32);
                        let rep_addr = self.ptr_add(slot, sp.replace_off);
                        self.store(Place::Mem(rep_addr, None), rep_iter, sp.replace_ty)?;
                        return self.canonical_owned(slot, ret_ty).map(Some);
                    }
                }
                if is_string
                    && name == "drain"
                    && values.len() == 2
                    && self.world.tys.kind(ret_ty) == K::Adt
                    && self.world.path_small(self.world.tys.a(ret_ty)) == "alloc::string::Drain"
                    && let Some((str_off, _)) = self.adt_field_by_name(ret_ty, "string")?
                    && let Some((start_off, _)) = self.adt_field_by_name(ret_ty, "start")?
                    && let Some((end_off, _)) = self.adt_field_by_name(ret_ty, "end")?
                    && let Some((iter_off, iter_ty)) = self.adt_field_by_name(ret_ty, "iter")?
                    && let Some(ch) = self.chars_iter_offsets(iter_ty)?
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
                    let lo_p = self.b.cast(CastOp::Bitcast, Type::Ptr, lo);
                    let hi_p = self.b.cast(CastOp::Bitcast, Type::Ptr, hi);
                    let it_ptr = self.b.binary(BinaryOp::Iadd, ptr, lo_p);
                    let it_end = self.b.binary(BinaryOp::Iadd, ptr, hi_p);
                    let lay = self.lay(ret_ty)?;
                    let slot = self.slot(lay.size.max(1), lay.align)?;
                    self.b.store(MemFlags::aligned(8), addr, slot, str_off as i32);
                    self.b.store(MemFlags::aligned(8), lo, slot, start_off as i32);
                    self.b.store(MemFlags::aligned(8), hi, slot, end_off as i32);
                    let iter_dst = self.ptr_add(slot, iter_off);
                    self.b.store(MemFlags::aligned(8), it_ptr, iter_dst, ch.ptr_off as i32);
                    self.b.store(MemFlags::aligned(8), it_end, iter_dst, ch.end_off as i32);
                    return self.canonical_owned(slot, ret_ty).map(Some);
                }
                if is_string
                    && name == "replace_range"
                    && values.len() == 3
                    && self.world.tys.kind(values[2].1).is_ref()
                    && self.world.tys.inner(values[2].1) == Tys::STR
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
                    self.emit_panic_msg(None, "replace_range out of bounds", expr)?;
                    self.b.switch_to_block(ok_bb);
                    let (rptr, rlen) = self.pair(values[2].0, values[2].1)?;
                    let removed = self.b.binary(BinaryOp::Isub, hi, lo);
                    let tail_len = self.b.binary(BinaryOp::Isub, len, hi);
                    let base_len = self.b.binary(BinaryOp::Isub, len, removed);
                    let new_len = self.b.binary(BinaryOp::Iadd, base_len, rlen);
                    if let (Some(alloc_fn), Some(realloc_fn)) = (self.alloc_import("__rust_alloc"), self.alloc_import("__rust_realloc")) {
                        let need_grow = self.b.icmp(IntCC::Ugt, new_len, len);
                        let grow_bb = self.b.create_block();
                        let after_grow = self.b.create_block();
                        self.b.brif(need_grow, grow_bb, &[], after_grow, &[]);
                        self.b.switch_to_block(grow_bb);
                        let extra = self.b.binary(BinaryOp::Isub, new_len, len);
                        emit_byte_vec_grow_tb(&mut self.b, addr, ptr_off, cap_off, len_off, extra, alloc_fn, realloc_fn);
                        self.b.jump(after_grow, &[]);
                        self.b.switch_to_block(after_grow);
                        let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                        let zero = self.b.iconst(Type::I64, 0);
                        let has_tail = self.b.icmp(IntCC::Ne, tail_len, zero);
                        let mv_bb = self.b.create_block();
                        let after_mv = self.b.create_block();
                        self.b.brif(has_tail, mv_bb, &[], after_mv, &[]);
                        self.b.switch_to_block(mv_bb);
                        let hi_p = self.b.cast(CastOp::Bitcast, Type::Ptr, hi);
                        let src_tail = self.b.binary(BinaryOp::Iadd, ptr, hi_p);
                        let dst_off = self.b.binary(BinaryOp::Iadd, lo, rlen);
                        let dst_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, dst_off);
                        let dst_tail = self.b.binary(BinaryOp::Iadd, ptr, dst_off_p);
                        self.b.memmove(dst_tail, src_tail, tail_len);
                        self.b.jump(after_mv, &[]);
                        self.b.switch_to_block(after_mv);
                        let has_rep = self.b.icmp(IntCC::Ne, rlen, zero);
                        let cp_bb = self.b.create_block();
                        let after_cp = self.b.create_block();
                        self.b.brif(has_rep, cp_bb, &[], after_cp, &[]);
                        self.b.switch_to_block(cp_bb);
                        let lo_p = self.b.cast(CastOp::Bitcast, Type::Ptr, lo);
                        let dst_rep = self.b.binary(BinaryOp::Iadd, ptr, lo_p);
                        self.b.memcpy(dst_rep, rptr, rlen);
                        self.b.jump(after_cp, &[]);
                        self.b.switch_to_block(after_cp);
                        self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                        return Ok(Some(V::Zst));
                    }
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
                    && self.can_binary_search_cmp_ty(elem_ty)?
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
        if matches!(name.as_str(), "max" | "min" | "clamp") {
            let path = self.world.path_small(def);
            if matches!(name.as_str(), "max" | "min")
                && values.len() == 1
                && self.world.tys.kind(ret_ty) == K::Adt
                && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
                && self.world.tys.args_of(ret_ty).len() == 1
                && let Some(item_ty) = self.iter_item_ty(recv_ty)?
                && item_ty == self.world.tys.arg(ret_ty, 0)
                && let Some(opt_def) = self.world.prelude_def("Option", true)
                && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
                && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
                && let Some(ord_def) = self.world.path_def("core::cmp::Ordering")
                && let Some(equal_v) = self.adt_variant_by_name(ord_def, "Equal")
            {
                let ord_ty = self.world.tys.adt(ord_def, &[]);
                let item_ref_ty = self.world.tys.reference(item_ty, false);
                let can_cmp = self.can_inline_cmp_ty(item_ty)?
                    || (!matches!(self.world.tys.kind(item_ty), K::Str | K::Slice | K::Dyn)
                        && self
                            .world
                            .path_def("core::cmp::Ord")
                            .and_then(|t| self.world.trait_method(t, "cmp"))
                            .and_then(|m| self.world.resolve_trait_call(m, &[item_ty]))
                            .is_some_and(|(impl_fn, rlist)| {
                                let rargs = self.world.tys.tuple(&rlist);
                                !self.world.ext.def_src.contains_key(&impl_fn) || self.world.ext_mono(impl_fn, rargs).is_some()
                            }));
                if can_cmp {
                    let recv_lay = self.lay(recv_ty)?;
                    let iter_addr = if recv_lay.size == 0 {
                        self.slot(1, 1)?
                    } else {
                        let p = self.spill(values[0].0, recv_ty)?;
                        self.place_addr(p, recv_ty, expr)?
                    };
                    let item_lay = self.lay(item_ty)?;
                    let best_slot = self.slot(item_lay.size.max(1), item_lay.align.max(1))?;
                    let has_best = self.b.declare_var(Type::I8);
                    let zero8 = self.b.iconst(Type::I8, 0);
                    let one8 = self.b.iconst(Type::I8, 1);
                    self.b.def_var(has_best, zero8);
                    let hdr = self.b.create_block();
                    let body = self.b.create_block();
                    let first_bb = self.b.create_block();
                    let cmp_bb = self.b.create_block();
                    let replace_bb = self.b.create_block();
                    let keep_bb = self.b.create_block();
                    let done = self.b.create_block();
                    self.b.jump(hdr, &[]);
                    self.b.switch_to_block(hdr);
                    if let Some(nv) = self.emit_iter_next(iter_addr, recv_ty, ret_ty, expr)? {
                        if !self.dead() {
                            let np = self.spill(nv, ret_ty)?;
                            let is_some = self
                                .variant_test(np, ret_ty, some_v)?
                                .ok_or(Error::Unsupported("Option::Some", expr))?;
                            self.b.brif(is_some, body, &[], done, &[]);
                            self.b.switch_to_block(body);
                            let pay_p = self.project_field_any(np, ret_ty, some_v, 0, expr)?;
                            let pay_a = self.place_addr(pay_p, item_ty, expr)?;
                            let hb = self.b.use_var(has_best);
                            let is_first = self.b.icmp(IntCC::Eq, hb, zero8);
                            self.b.brif(is_first, first_bb, &[], cmp_bb, &[]);
                            self.b.switch_to_block(first_bb);
                            let iv0 = self.read(Place::Mem(pay_a, None), item_ty)?;
                            self.store(Place::Mem(best_slot, None), iv0, item_ty)?;
                            self.b.def_var(has_best, one8);
                            self.b.jump(hdr, &[]);
                            self.b.switch_to_block(cmp_bb);
                            let ord_val = if let Some(v) =
                                self.try_inline_cmp((V::Scalar(pay_a), item_ref_ty), (V::Scalar(best_slot), item_ref_ty), ord_ty, expr)?
                            {
                                v
                            } else {
                                let ord_trait = self.world.path_def("core::cmp::Ord").expect("Ord");
                                let cmp_def = self.world.trait_method(ord_trait, "cmp").expect("cmp");
                                let (impl_fn, rlist) = self.world.resolve_trait_call(cmp_def, &[item_ty]).expect("cmp impl");
                                let rargs = self.world.tys.tuple(&rlist);
                                let abi = self.abi_for(impl_fn, rargs, expr)?;
                                self.call_args(
                                    &abi,
                                    &[(V::Scalar(pay_a), item_ref_ty), (V::Scalar(best_slot), item_ref_ty)],
                                    ord_ty,
                                )?
                            };
                            let ord_s = self.scalar(ord_val, ord_ty)?;
                            let eq_v = self.construct(ord_ty, equal_v, &[])?;
                            let eq_s = self.scalar(eq_v, ord_ty)?;
                            let take_new = if name == "max" {
                                self.b.icmp(IntCC::Sge, ord_s, eq_s)
                            } else {
                                self.b.icmp(IntCC::Slt, ord_s, eq_s)
                            };
                            self.b.brif(take_new, replace_bb, &[], keep_bb, &[]);
                            self.b.switch_to_block(replace_bb);
                            if self.needs_drop(item_ty)? {
                                self.drop_glue(best_slot, item_ty, None)?;
                            }
                            if !self.dead() {
                                let iv1 = self.read(Place::Mem(pay_a, None), item_ty)?;
                                self.store(Place::Mem(best_slot, None), iv1, item_ty)?;
                                self.b.jump(hdr, &[]);
                            }
                            self.b.switch_to_block(keep_bb);
                            if self.needs_drop(item_ty)? {
                                self.drop_glue(pay_a, item_ty, None)?;
                            }
                            if !self.dead() {
                                self.b.jump(hdr, &[]);
                            }
                        }
                        self.b.switch_to_block(done);
                        if self.needs_drop(recv_ty)? {
                            self.drop_glue(iter_addr, recv_ty, None)?;
                        }
                        let dest = self.dest(ret_ty)?;
                        let out_some = self.b.create_block();
                        let out_none = self.b.create_block();
                        let join = self.b.create_block();
                        let hb_end = self.b.use_var(has_best);
                        let got = self.b.icmp(IntCC::Ne, hb_end, zero8);
                        self.b.brif(got, out_some, &[], out_none, &[]);
                        self.b.switch_to_block(out_some);
                        let bv = self.read(Place::Mem(best_slot, None), item_ty)?;
                        let sv = self.construct(ret_ty, some_v, &[bv])?;
                        if let Some(d) = dest {
                            self.store(d, sv, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(out_none);
                        let nv_out = self.construct(ret_ty, none_v, &[])?;
                        if let Some(d) = dest {
                            self.store(d, nv_out, ret_ty)?;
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
            if matches!(path.as_str(), "core::cmp::Ord::max" | "core::cmp::Ord::min")
                && values.len() == 2
                && values[0].1 == ret_ty
                && values[1].1 == ret_ty
                && let Some(ord_def) = self.world.path_def("core::cmp::Ordering")
                && let Some(equal_v) = self.adt_variant_by_name(ord_def, "Equal")
            {
                let ord_ty = self.world.tys.adt(ord_def, &[]);
                let ref_ty = self.world.tys.reference(ret_ty, false);
                let lp = self.spill(values[0].0, ret_ty)?;
                let rp = self.spill(values[1].0, ret_ty)?;
                let laddr = self.place_addr(lp, ret_ty, expr)?;
                let raddr = self.place_addr(rp, ret_ty, expr)?;
                let ord_val = if let Some(v) = self.try_inline_cmp((V::Scalar(laddr), ref_ty), (V::Scalar(raddr), ref_ty), ord_ty, expr)? {
                    Some(v)
                } else if !matches!(self.world.tys.kind(ret_ty), K::Str | K::Slice | K::Dyn)
                    && let Some(ord_trait) = self.world.path_def("core::cmp::Ord")
                    && let Some(cmp_def) = self.world.trait_method(ord_trait, "cmp")
                    && let Some((impl_fn, rlist)) = self.world.resolve_trait_call(cmp_def, &[ret_ty])
                    && {
                        let rargs = self.world.tys.tuple(&rlist);
                        !self.world.ext.def_src.contains_key(&impl_fn) || self.world.ext_mono(impl_fn, rargs).is_some()
                    }
                {
                    let rargs = self.world.tys.tuple(&rlist);
                    let abi = self.abi_for(impl_fn, rargs, expr)?;
                    Some(self.call_args(&abi, &[(V::Scalar(laddr), ref_ty), (V::Scalar(raddr), ref_ty)], ord_ty)?)
                } else {
                    None
                };
                if let Some(ord_val) = ord_val {
                    let ord_s = self.scalar(ord_val, ord_ty)?;
                    let eq_v = self.construct(ord_ty, equal_v, &[])?;
                    let eq_s = self.scalar(eq_v, ord_ty)?;
                    let is_gt = self.b.icmp(IntCC::Sgt, ord_s, eq_s);
                    let take_lhs = if name == "max" {
                        is_gt
                    } else {
                        let one8 = self.b.iconst(Type::I8, 1);
                        self.b.binary(BinaryOp::Bxor, is_gt, one8)
                    };
                    let dest = self.dest(ret_ty)?;
                    let lhs_bb = self.b.create_block();
                    let rhs_bb = self.b.create_block();
                    let join = self.b.create_block();
                    let need_drop = self.needs_drop(ret_ty)?;
                    self.b.brif(take_lhs, lhs_bb, &[], rhs_bb, &[]);

                    self.b.switch_to_block(lhs_bb);
                    if need_drop {
                        self.drop_glue(raddr, ret_ty, None)?;
                    }
                    if !self.dead() {
                        let lv = self.read(Place::Mem(laddr, None), ret_ty)?;
                        if let Some(d) = dest {
                            self.store(d, lv, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                    }

                    self.b.switch_to_block(rhs_bb);
                    if need_drop {
                        self.drop_glue(laddr, ret_ty, None)?;
                    }
                    if !self.dead() {
                        let rv = self.read(Place::Mem(raddr, None), ret_ty)?;
                        if let Some(d) = dest {
                            self.store(d, rv, ret_ty)?;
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
            if path == "core::cmp::Ord::clamp"
                && values.len() == 3
                && values[0].1 == ret_ty
                && values[1].1 == ret_ty
                && values[2].1 == ret_ty
                && let Some(ord_def) = self.world.path_def("core::cmp::Ordering")
                && let Some(equal_v) = self.adt_variant_by_name(ord_def, "Equal")
            {
                let ord_ty = self.world.tys.adt(ord_def, &[]);
                let ref_ty = self.world.tys.reference(ret_ty, false);
                let sp = self.spill(values[0].0, ret_ty)?;
                let minp = self.spill(values[1].0, ret_ty)?;
                let maxp = self.spill(values[2].0, ret_ty)?;
                let saddr = self.place_addr(sp, ret_ty, expr)?;
                let minaddr = self.place_addr(minp, ret_ty, expr)?;
                let maxaddr = self.place_addr(maxp, ret_ty, expr)?;
                let cmp_pair = |this: &mut Self, a: Value, b: Value| -> R<Option<Value>> {
                    let ov = if let Some(v) = this.try_inline_cmp((V::Scalar(a), ref_ty), (V::Scalar(b), ref_ty), ord_ty, expr)? {
                        Some(v)
                    } else if !matches!(this.world.tys.kind(ret_ty), K::Str | K::Slice | K::Dyn)
                        && let Some(ord_trait) = this.world.path_def("core::cmp::Ord")
                        && let Some(cmp_def) = this.world.trait_method(ord_trait, "cmp")
                        && let Some((impl_fn, rlist)) = this.world.resolve_trait_call(cmp_def, &[ret_ty])
                        && {
                            let rargs = this.world.tys.tuple(&rlist);
                            !this.world.ext.def_src.contains_key(&impl_fn) || this.world.ext_mono(impl_fn, rargs).is_some()
                        }
                    {
                        let rargs = this.world.tys.tuple(&rlist);
                        let abi = this.abi_for(impl_fn, rargs, expr)?;
                        Some(this.call_args(&abi, &[(V::Scalar(a), ref_ty), (V::Scalar(b), ref_ty)], ord_ty)?)
                    } else {
                        None
                    };
                    match ov {
                        Some(v) => this.scalar(v, ord_ty).map(Some),
                        None => Ok(None),
                    }
                };
                if let Some(c_mm) = cmp_pair(self, minaddr, maxaddr)? {
                    let eq_v = self.construct(ord_ty, equal_v, &[])?;
                    let eq_s = self.scalar(eq_v, ord_ty)?;
                    let bad = self.b.icmp(IntCC::Sgt, c_mm, eq_s);
                    let panic_bb = self.b.create_block();
                    let ok_bb = self.b.create_block();
                    let lt_min_bb = self.b.create_block();
                    let chk_max_bb = self.b.create_block();
                    let gt_max_bb = self.b.create_block();
                    let keep_bb = self.b.create_block();
                    let join = self.b.create_block();
                    let dest = self.dest(ret_ty)?;
                    let need_drop = self.needs_drop(ret_ty)?;
                    self.b.brif(bad, panic_bb, &[], ok_bb, &[]);

                    self.b.switch_to_block(panic_bb);
                    self.b.set_cold(panic_bb);
                    self.emit_panic_msg(None, "min > max", expr)?;

                    self.b.switch_to_block(ok_bb);
                    let c_lo = cmp_pair(self, saddr, minaddr)?.expect("clamp cmp");
                    let is_lt = self.b.icmp(IntCC::Slt, c_lo, eq_s);
                    self.b.brif(is_lt, lt_min_bb, &[], chk_max_bb, &[]);

                    self.b.switch_to_block(lt_min_bb);
                    if need_drop {
                        self.drop_glue(saddr, ret_ty, None)?;
                        if !self.dead() {
                            self.drop_glue(maxaddr, ret_ty, None)?;
                        }
                    }
                    if !self.dead() {
                        let v = self.read(Place::Mem(minaddr, None), ret_ty)?;
                        if let Some(d) = dest {
                            self.store(d, v, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                    }

                    self.b.switch_to_block(chk_max_bb);
                    let c_hi = cmp_pair(self, saddr, maxaddr)?.expect("clamp cmp");
                    let is_gt = self.b.icmp(IntCC::Sgt, c_hi, eq_s);
                    self.b.brif(is_gt, gt_max_bb, &[], keep_bb, &[]);

                    self.b.switch_to_block(gt_max_bb);
                    if need_drop {
                        self.drop_glue(saddr, ret_ty, None)?;
                        if !self.dead() {
                            self.drop_glue(minaddr, ret_ty, None)?;
                        }
                    }
                    if !self.dead() {
                        let v = self.read(Place::Mem(maxaddr, None), ret_ty)?;
                        if let Some(d) = dest {
                            self.store(d, v, ret_ty)?;
                        }
                        self.b.jump(join, &[]);
                    }

                    self.b.switch_to_block(keep_bb);
                    if need_drop {
                        self.drop_glue(minaddr, ret_ty, None)?;
                        if !self.dead() {
                            self.drop_glue(maxaddr, ret_ty, None)?;
                        }
                    }
                    if !self.dead() {
                        let v = self.read(Place::Mem(saddr, None), ret_ty)?;
                        if let Some(d) = dest {
                            self.store(d, v, ret_ty)?;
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
        if name == "step_by"
            && values.len() == 2
            && values[1].1 == Tys::USIZE
            && let Some(sb) = self.step_by_iter_offsets(ret_ty)?
            && values[0].1 == sb.iter_ty
        {
            let step = self.scalar(values[1].0, Tys::USIZE)?;
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let ok = self.b.icmp(IntCC::Ne, step, zero64);
            let ok_bb = self.b.create_block();
            let fail_bb = self.b.create_block();
            self.b.brif(ok, ok_bb, &[], fail_bb, &[]);
            self.b.switch_to_block(fail_bb);
            self.b.set_cold(fail_bb);
            self.emit_panic_msg(None, "assertion failed: step != 0", expr)?;
            self.b.switch_to_block(ok_bb);
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align)?;
            let it_dst = self.ptr_add(slot, sb.iter_off);
            self.store(Place::Mem(it_dst, None), values[0].0, sb.iter_ty)?;
            let smo = self.b.binary(BinaryOp::Isub, step, one64);
            self.b.store(MemFlags::aligned(8), smo, slot, sb.step_minus_one_off as i32);
            let one8 = self.b.iconst(Type::I8, 1);
            self.b.store(MemFlags::aligned(1), one8, slot, sb.first_take_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "cmp"
            && values.len() == 2
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "core::cmp::Ordering"
            && let Some(item_a) = self.iter_item_ty(values[0].1)?
            && let Some(item_b) = self.iter_item_ty(values[1].1)?
            && item_a == item_b
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
        {
            let ord_def = self.world.tys.a(ret_ty);
            if let (Some(less_v), Some(equal_v), Some(greater_v)) = (
                self.adt_variant_by_name(ord_def, "Less"),
                self.adt_variant_by_name(ord_def, "Equal"),
                self.adt_variant_by_name(ord_def, "Greater"),
            ) {
                let it_a_ty = values[0].1;
                let it_b_ty = values[1].1;
                let pa = self.spill(values[0].0, it_a_ty)?;
                let aa = self.place_addr(pa, it_a_ty, expr)?;
                let pb = self.spill(values[1].0, it_b_ty)?;
                let ab = self.place_addr(pb, it_b_ty, expr)?;
                let opt_ty = self.world.tys.adt(opt_def, &[item_a]);
                let less = self.construct(ret_ty, less_v, &[])?;
                let equal = self.construct(ret_ty, equal_v, &[])?;
                let greater = self.construct(ret_ty, greater_v, &[])?;
                let ls_s = self.scalar(less, ret_ty)?;
                let eq_s = self.scalar(equal, ret_ty)?;
                let gt_s = self.scalar(greater, ret_ty)?;
                let res_var = self.b.declare_var(self.b.body.value_type(eq_s));
                self.b.def_var(res_var, eq_s);
                let hdr = self.b.create_block();
                let a_some = self.b.create_block();
                let a_none = self.b.create_block();
                let both_some = self.b.create_block();
                let a_gt = self.b.create_block();
                let a_lt = self.b.create_block();
                let done = self.b.create_block();
                self.b.jump(hdr, &[]);

                self.b.switch_to_block(hdr);
                let Some(va) = self.emit_iter_next(aa, it_a_ty, opt_ty, expr)? else {
                    return Ok(None);
                };
                let Some(vb) = self.emit_iter_next(ab, it_b_ty, opt_ty, expr)? else {
                    return Ok(None);
                };
                let spa = self.spill(va, opt_ty)?;
                let spb = self.spill(vb, opt_ty)?;
                let has_a = self.variant_test(spa, opt_ty, some_v)?;
                let has_b = self.variant_test(spb, opt_ty, some_v)?;
                if let Some(ca) = has_a {
                    self.b.brif(ca, a_some, &[], a_none, &[]);
                } else {
                    self.b.jump(a_some, &[]);
                }

                self.b.switch_to_block(a_none);
                if let Some(cb) = has_b {
                    self.b.brif(cb, a_lt, &[], done, &[]);
                } else {
                    self.b.jump(a_lt, &[]);
                }

                self.b.switch_to_block(a_lt);
                if self.needs_drop(item_a)? {
                    let fpb = self.project_field_any(spb, opt_ty, some_v, 0, expr)?;
                    let fab = self.place_addr(fpb, item_a, expr)?;
                    let pad = self.cleanup_pad()?;
                    self.drop_glue(fab, item_a, pad)?;
                }
                self.b.def_var(res_var, ls_s);
                self.b.jump(done, &[]);

                self.b.switch_to_block(a_some);
                if let Some(cb) = has_b {
                    self.b.brif(cb, both_some, &[], a_gt, &[]);
                } else {
                    self.b.jump(both_some, &[]);
                }

                self.b.switch_to_block(a_gt);
                if self.needs_drop(item_a)? {
                    let fpa = self.project_field_any(spa, opt_ty, some_v, 0, expr)?;
                    let faa = self.place_addr(fpa, item_a, expr)?;
                    let pad = self.cleanup_pad()?;
                    self.drop_glue(faa, item_a, pad)?;
                }
                self.b.def_var(res_var, gt_s);
                self.b.jump(done, &[]);

                self.b.switch_to_block(both_some);
                let fpa = self.project_field_any(spa, opt_ty, some_v, 0, expr)?;
                let faa = self.place_addr(fpa, item_a, expr)?;
                let fpb = self.project_field_any(spb, opt_ty, some_v, 0, expr)?;
                let fab = self.place_addr(fpb, item_a, expr)?;
                let iref = self.world.tys.reference(item_a, false);
                let cmp_v = if let Some(cv) = self.try_inline_cmp((V::Scalar(faa), iref), (V::Scalar(fab), iref), ret_ty, expr)? {
                    cv
                } else if let Some(ord_trait) = self.world.path_def("core::cmp::Ord")
                    && let Some(cmp_fn) = self.world.trait_method(ord_trait, "cmp")
                {
                    let cargs = self.world.tys.tuple(&[item_a]);
                    let cabi = self.abi_for(cmp_fn, cargs, expr)?;
                    self.call_args(&cabi, &[(V::Scalar(faa), iref), (V::Scalar(fab), iref)], ret_ty)?
                } else {
                    return Ok(None);
                };
                if self.needs_drop(item_a)? {
                    let pad = self.cleanup_pad()?;
                    self.drop_glue(faa, item_a, pad)?;
                    self.drop_glue(fab, item_a, pad)?;
                }
                let cmp_s = self.scalar(cmp_v, ret_ty)?;
                let is_eq = self.b.icmp(IntCC::Eq, cmp_s, eq_s);
                let diff_bb = self.b.create_block();
                self.b.brif(is_eq, hdr, &[], diff_bb, &[]);

                self.b.switch_to_block(diff_bb);
                self.b.def_var(res_var, cmp_s);
                self.b.jump(done, &[]);

                self.b.switch_to_block(done);
                if self.needs_drop(it_a_ty)? {
                    let pad = self.cleanup_pad()?;
                    self.drop_glue(aa, it_a_ty, pad)?;
                }
                if self.needs_drop(it_b_ty)? {
                    let pad = self.cleanup_pad()?;
                    self.drop_glue(ab, it_b_ty, pad)?;
                }
                return Ok(Some(V::Scalar(self.b.use_var(res_var))));
            }
        }
        if matches!(name.as_str(), "next_if" | "next_if_eq")
            && values.len() == 2
            && self.world.tys.kind(values[0].1) == K::RefMut
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.tys.a(ret_ty) == opt_def
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
            && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
        {
            let inner = self.world.tys.inner(values[0].1);
            if let Some(pk) = self.peekable_iter_offsets(inner)?
                && self.iter_item_ty(pk.iter_ty)?.is_some()
                && ret_ty == pk.inner_opt_ty
            {
                let iter_addr = self.scalar(values[0].0, values[0].1)?;
                let peeked_p = Place::Mem(self.ptr_add(iter_addr, pk.peeked_off), None);
                if let Some(has_peeked) = self.variant_test(peeked_p, pk.peeked_ty, some_v)? {
                    let dest = self.dest(ret_ty)?;
                    let fill_bb = self.b.create_block();
                    let ready_bb = self.b.create_block();
                    let check_bb = self.b.create_block();
                    let take_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join = self.b.create_block();
                    self.b.brif(has_peeked, ready_bb, &[], fill_bb, &[]);

                    self.b.switch_to_block(fill_bb);
                    let inner_addr = self.ptr_add(iter_addr, pk.iter_off);
                    let Some(next_val) = self.emit_iter_next(inner_addr, pk.iter_ty, pk.inner_opt_ty, expr)? else {
                        return Ok(None);
                    };
                    if !self.dead() {
                        let outer_some = self.construct(pk.peeked_ty, some_v, &[next_val])?;
                        self.store(peeked_p, outer_some, pk.peeked_ty)?;
                        self.b.jump(ready_bb, &[]);
                    }

                    self.b.switch_to_block(ready_bb);
                    let inner_opt_p = self.project_field_any(peeked_p, pk.peeked_ty, some_v, 0, expr)?;
                    let inner_is_some = self
                        .variant_test(inner_opt_p, pk.inner_opt_ty, some_v)?
                        .ok_or(Error::Unsupported("Peekable inner Option::Some", expr))?;
                    self.b.brif(inner_is_some, check_bb, &[], none_bb, &[]);

                    self.b.switch_to_block(check_bb);
                    let item_p = self.project_field_any(inner_opt_p, pk.inner_opt_ty, some_v, 0, expr)?;
                    let item_addr = self.place_addr(item_p, pk.item_ty, expr)?;
                    let item_ref_ty = self.world.tys.reference(pk.item_ty, false);
                    let item_ref = (V::Scalar(item_addr), item_ref_ty);
                    let matched_v = if name == "next_if_eq" {
                        if let Some(equal) = self.try_inline_eq(item_ref, values[1], false, expr)? {
                            equal
                        } else {
                            let eq = self
                                .world
                                .lang_def("eq")
                                .and_then(|d| self.world.trait_method(d, "eq"))
                                .ok_or(Error::Unsupported("PartialEq::eq", expr))?;
                            let rhs = self.world.tys.inner(values[1].1);
                            let args = self.world.tys.tuple(&[pk.item_ty, rhs]);
                            let abi = self.abi_for(eq, args, expr)?;
                            self.call_args(&abi, &[item_ref, values[1]], Tys::BOOL)?
                        }
                    } else {
                        self.call_callable_val(values[1].0, values[1].1, &[item_ref], Tys::BOOL, expr)?
                    };
                    if !self.dead() {
                        let matched = self.scalar(matched_v, Tys::BOOL)?;
                        self.b.brif(matched, take_bb, &[], none_bb, &[]);
                    }

                    self.b.switch_to_block(take_bb);
                    let inner_val = self.read(inner_opt_p, pk.inner_opt_ty)?;
                    if let Some(d) = dest {
                        self.store(d, inner_val, ret_ty)?;
                    }
                    let outer_none = self.construct(pk.peeked_ty, none_v, &[])?;
                    self.store(peeked_p, outer_none, pk.peeked_ty)?;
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
        if name == "peekable"
            && values.len() == 1
            && let Some(pk) = self.peekable_iter_offsets(ret_ty)?
            && values[0].1 == pk.iter_ty
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size, lay.align)?;
            let it_dst = self.ptr_add(slot, pk.iter_off);
            self.store(Place::Mem(it_dst, None), values[0].0, pk.iter_ty)?;
            let pk_dst = self.ptr_add(slot, pk.peeked_off);
            let outer_none = self.construct(pk.peeked_ty, none_v, &[])?;
            self.store(Place::Mem(pk_dst, None), outer_none, pk.peeked_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if matches!(name.as_str(), "peek" | "peek_mut")
            && values.len() == 1
            && self.world.tys.kind(values[0].1) == K::RefMut
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.tys.a(ret_ty) == opt_def
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
            && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
        {
            let inner = self.world.tys.inner(values[0].1);
            if let Some(pk) = self.peekable_iter_offsets(inner)?
                && self.iter_item_ty(pk.iter_ty)?.is_some()
            {
                let iter_addr = self.scalar(values[0].0, values[0].1)?;
                let peeked_p = Place::Mem(self.ptr_add(iter_addr, pk.peeked_off), None);
                if let Some(has_peeked) = self.variant_test(peeked_p, pk.peeked_ty, some_v)? {
                    let dest = self.dest(ret_ty)?;
                    let fill_bb = self.b.create_block();
                    let ready_bb = self.b.create_block();
                    let some_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join = self.b.create_block();
                    self.b.brif(has_peeked, ready_bb, &[], fill_bb, &[]);

                    self.b.switch_to_block(fill_bb);
                    let inner_addr = self.ptr_add(iter_addr, pk.iter_off);
                    let Some(next_val) = self.emit_iter_next(inner_addr, pk.iter_ty, pk.inner_opt_ty, expr)? else {
                        return Ok(None);
                    };
                    if !self.dead() {
                        let outer_some = self.construct(pk.peeked_ty, some_v, &[next_val])?;
                        self.store(peeked_p, outer_some, pk.peeked_ty)?;
                        self.b.jump(ready_bb, &[]);
                    }

                    self.b.switch_to_block(ready_bb);
                    let inner_opt_p = self.project_field_any(peeked_p, pk.peeked_ty, some_v, 0, expr)?;
                    let inner_is_some = self
                        .variant_test(inner_opt_p, pk.inner_opt_ty, some_v)?
                        .ok_or(Error::Unsupported("Peekable inner Option::Some", expr))?;
                    self.b.brif(inner_is_some, some_bb, &[], none_bb, &[]);

                    self.b.switch_to_block(some_bb);
                    let item_p = self.project_field_any(inner_opt_p, pk.inner_opt_ty, some_v, 0, expr)?;
                    let item_addr = self.place_addr(item_p, pk.item_ty, expr)?;
                    let sval = self.construct(ret_ty, some_v, &[V::Scalar(item_addr)])?;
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
        if name == "char_indices"
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && let Some((fo_off, it_off, _it_ty, ch)) = self.char_indices_iter_offsets(ret_ty)?
        {
            let (sptr, slen) = self.pair(values[0].0, recv_ty)?;
            let len_p = self.b.cast(CastOp::Bitcast, Type::Ptr, slen);
            let end = self.b.binary(BinaryOp::Iadd, sptr, len_p);
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            let zero = self.b.iconst(Type::I64, 0);
            self.b.store(MemFlags::aligned(8), zero, slot, fo_off as i32);
            self.b.store(MemFlags::aligned(8), sptr, slot, (it_off + ch.ptr_off) as i32);
            self.b.store(MemFlags::aligned(8), end, slot, (it_off + ch.end_off) as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if values.len() == 1
            && rk.is_ref()
            && name == "offset"
            && ret_ty == Tys::USIZE
            && let Some((front, _, _, _)) = self.char_indices_iter_offsets(self.world.tys.inner(recv_ty))?
        {
            let addr = self.scalar(values[0].0, recv_ty)?;
            return Ok(Some(V::Scalar(self.b.load(Type::I64, MemFlags::aligned(8), addr, front as i32))));
        }
        if name == "as_str"
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.kind(ret_ty) == K::Ref
            && self.world.tys.inner(ret_ty) == Tys::STR
            && let Some(ch) = self.remaining_chars_offsets(self.world.tys.inner(recv_ty))?
        {
            let addr = self.scalar(values[0].0, recv_ty)?;
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ch.ptr_off as i32);
            let end = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ch.end_off as i32);
            let start = self.b.cast(CastOp::Bitcast, Type::I64, ptr);
            let end = self.b.cast(CastOp::Bitcast, Type::I64, end);
            let len = self.b.binary(BinaryOp::Isub, end, start);
            return Ok(Some(V::Pair(ptr, len)));
        }
        if name == "chars"
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && let Some(ch) = self.chars_iter_offsets(ret_ty)?
        {
            let (sptr, slen) = self.pair(values[0].0, recv_ty)?;
            let len_p = self.b.cast(CastOp::Bitcast, Type::Ptr, slen);
            let end = self.b.binary(BinaryOp::Iadd, sptr, len_p);
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            self.b.store(MemFlags::aligned(8), sptr, slot, ch.ptr_off as i32);
            self.b.store(MemFlags::aligned(8), end, slot, ch.end_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if matches!(name.as_str(), "chunks" | "chunks_mut" | "rchunks" | "rchunks_mut")
            && values.len() == 2
            && self.world.tys.kind(values[0].1).is_ref()
            && values[1].1 == Tys::USIZE
            && let Some(ck) = self.chunks_iter_offsets(ret_ty)?
        {
            let inner = self.world.tys.inner(values[0].1);
            if let Some((ptr, len, elem_ty)) = self.extract_slice_pair(values[0].0, values[0].1, inner)?
                && elem_ty == ck.elem_ty
            {
                let cs = self.scalar(values[1].0, Tys::USIZE)?;
                let zero = self.b.iconst(Type::I64, 0);
                let is_zero = self.b.icmp(IntCC::Eq, cs, zero);
                let panic_bb = self.b.create_block();
                let ok_bb = self.b.create_block();
                self.b.brif(is_zero, panic_bb, &[], ok_bb, &[]);
                self.b.switch_to_block(panic_bb);
                self.b.set_cold(panic_bb);
                self.emit_panic_msg(None, "chunk size must be non-zero", expr)?;
                self.b.switch_to_block(ok_bb);
                let lay = self.lay(ret_ty)?;
                let slot = self.slot(lay.size, lay.align)?;
                self.b.store(MemFlags::aligned(8), ptr, slot, ck.v_off as i32);
                self.b.store(MemFlags::aligned(8), len, slot, (ck.v_off + 8) as i32);
                self.b.store(MemFlags::aligned(8), cs, slot, ck.cs_off as i32);
                return self.canonical_owned(slot, ret_ty).map(Some);
            }
        }
        if matches!(
            name.as_str(),
            "chunks_exact" | "chunks_exact_mut" | "rchunks_exact" | "rchunks_exact_mut"
        ) && values.len() == 2
            && self.world.tys.kind(values[0].1).is_ref()
            && values[1].1 == Tys::USIZE
            && let Some(ck) = self.chunks_iter_offsets(ret_ty)?
            && let Some((rem_off, _)) = self.adt_field_by_name(ret_ty, "rem")?
        {
            let inner = self.world.tys.inner(values[0].1);
            if let Some((ptr, len, elem_ty)) = self.extract_slice_pair(values[0].0, values[0].1, inner)?
                && elem_ty == ck.elem_ty
            {
                let sz = self.scalar(values[1].0, Tys::USIZE)?;
                let zero = self.b.iconst(Type::I64, 0);
                let is_zero = self.b.icmp(IntCC::Eq, sz, zero);
                let panic_bb = self.b.create_block();
                let ok_bb = self.b.create_block();
                self.b.brif(is_zero, panic_bb, &[], ok_bb, &[]);
                self.b.switch_to_block(panic_bb);
                self.b.set_cold(panic_bb);
                self.emit_panic_msg(None, "chunk size must be non-zero", expr)?;
                self.b.switch_to_block(ok_bb);
                let rem_len = self.b.binary(BinaryOp::Urem, len, sz);
                let fst_len = self.b.binary(BinaryOp::Isub, len, rem_len);
                let elem_lay = self.lay(elem_ty)?;
                let (v_ptr, rem_ptr) = if ck.is_rev {
                    let vp = if elem_lay.size == 0 {
                        ptr
                    } else {
                        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                        let off = self.b.binary(BinaryOp::Imul, rem_len, es);
                        let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                        self.b.binary(BinaryOp::Iadd, ptr, off_p)
                    };
                    (vp, ptr)
                } else {
                    let rp = if elem_lay.size == 0 {
                        ptr
                    } else {
                        let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                        let off = self.b.binary(BinaryOp::Imul, fst_len, es);
                        let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                        self.b.binary(BinaryOp::Iadd, ptr, off_p)
                    };
                    (ptr, rp)
                };
                let lay = self.lay(ret_ty)?;
                let slot = self.slot(lay.size, lay.align)?;
                self.b.store(MemFlags::aligned(8), v_ptr, slot, ck.v_off as i32);
                self.b.store(MemFlags::aligned(8), fst_len, slot, (ck.v_off + 8) as i32);
                self.b.store(MemFlags::aligned(8), rem_ptr, slot, rem_off as i32);
                self.b.store(MemFlags::aligned(8), rem_len, slot, (rem_off + 8) as i32);
                self.b.store(MemFlags::aligned(8), sz, slot, ck.cs_off as i32);
                return self.canonical_owned(slot, ret_ty).map(Some);
            }
        }
        if matches!(name.as_str(), "remainder" | "into_remainder") && values.len() == 1 {
            let is_ref = self.world.tys.kind(values[0].1).is_ref();
            let it_ty = if is_ref { self.world.tys.inner(values[0].1) } else { values[0].1 };
            if self.world.tys.kind(it_ty) == K::Adt
                && matches!(
                    self.world.path_small(self.world.tys.a(it_ty)).as_str(),
                    "core::slice::iter::ChunksExact"
                        | "core::slice::iter::ChunksExactMut"
                        | "core::slice::iter::RChunksExact"
                        | "core::slice::iter::RChunksExactMut"
                )
                && let Some((rem_off, _)) = self.adt_field_by_name(it_ty, "rem")?
            {
                let addr = if is_ref {
                    self.scalar(values[0].0, values[0].1)?
                } else {
                    let p = self.spill(values[0].0, it_ty)?;
                    self.place_addr(p, it_ty, expr)?
                };
                let rptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, rem_off as i32);
                let rlen = self.b.load(Type::I64, MemFlags::aligned(8), addr, (rem_off + 8) as i32);
                return Ok(Some(V::Pair(rptr, rlen)));
            }
        }
        if name == "windows"
            && values.len() == 2
            && self.world.tys.kind(values[0].1).is_ref()
            && values[1].1 == Tys::USIZE
            && let Some(w) = self.windows_iter_offsets(ret_ty)?
        {
            let inner = self.world.tys.inner(values[0].1);
            if let Some((ptr, len, elem_ty)) = self.extract_slice_pair(values[0].0, values[0].1, inner)?
                && elem_ty == w.elem_ty
            {
                let sz = self.scalar(values[1].0, Tys::USIZE)?;
                let zero = self.b.iconst(Type::I64, 0);
                let is_zero = self.b.icmp(IntCC::Eq, sz, zero);
                let panic_bb = self.b.create_block();
                let ok_bb = self.b.create_block();
                self.b.brif(is_zero, panic_bb, &[], ok_bb, &[]);
                self.b.switch_to_block(panic_bb);
                self.b.set_cold(panic_bb);
                self.emit_panic_msg(None, "window size must be non-zero", expr)?;
                self.b.switch_to_block(ok_bb);
                let lay = self.lay(ret_ty)?;
                let slot = self.slot(lay.size, lay.align)?;
                self.b.store(MemFlags::aligned(8), ptr, slot, w.v_off as i32);
                self.b.store(MemFlags::aligned(8), len, slot, (w.v_off + 8) as i32);
                self.b.store(MemFlags::aligned(8), sz, slot, w.size_off as i32);
                return self.canonical_owned(slot, ret_ty).map(Some);
            }
        }
        if matches!(name.as_str(), "rotate_right" | "rotate_left")
            && values.len() == 2
            && self.world.tys.kind(values[0].1) == K::RefMut
            && values[1].1 == Tys::USIZE
            && ret_ty == Tys::UNIT
        {
            let inner = self.world.tys.inner(values[0].1);
            if let Some((ptr, len, elem_ty)) = self.extract_slice_pair(values[0].0, values[0].1, inner)? {
                let k = self.scalar(values[1].0, Tys::USIZE)?;
                let oob = self.b.icmp(IntCC::Ugt, k, len);
                let panic_bb = self.b.create_block();
                let ok_bb = self.b.create_block();
                self.b.brif(oob, panic_bb, &[], ok_bb, &[]);
                self.b.switch_to_block(panic_bb);
                self.b.set_cold(panic_bb);
                self.emit_panic_msg(None, "slice rotation out of bounds", expr)?;
                self.b.switch_to_block(ok_bb);
                let elem_lay = self.lay(elem_ty)?;
                if elem_lay.size > 0 {
                    let zero = self.b.iconst(Type::I64, 0);
                    let mid = if name == "rotate_right" {
                        self.b.binary(BinaryOp::Isub, len, k)
                    } else {
                        k
                    };
                    let nz_mid = self.b.icmp(IntCC::Ne, mid, zero);
                    let lt_len = self.b.icmp(IntCC::Ult, mid, len);
                    let do_rot = self.b.binary(BinaryOp::Band, nz_mid, lt_len);
                    let rot_bb = self.b.create_block();
                    let done_bb = self.b.create_block();
                    self.b.brif(do_rot, rot_bb, &[], done_bb, &[]);
                    self.b.switch_to_block(rot_bb);
                    self.emit_slice_reverse_range(ptr, zero, mid, elem_lay.size, elem_lay.align)?;
                    self.emit_slice_reverse_range(ptr, mid, len, elem_lay.size, elem_lay.align)?;
                    self.emit_slice_reverse_range(ptr, zero, len, elem_lay.size, elem_lay.align)?;
                    self.b.jump(done_bb, &[]);
                    self.b.switch_to_block(done_bb);
                }
                return Ok(Some(V::Zst));
            }
        }
        if name == "copy_within"
            && values.len() == 3
            && self.world.tys.kind(values[0].1) == K::RefMut
            && values[2].1 == Tys::USIZE
            && ret_ty == Tys::UNIT
        {
            let inner = self.world.tys.inner(values[0].1);
            if let Some((ptr, len, elem_ty)) = self.extract_slice_pair(values[0].0, values[0].1, inner)?
                && let Some((lo, hi, extra_ok)) = self.unpack_usize_range(values[1].0, values[1].1, len, expr)?
            {
                let dest = self.scalar(values[2].0, Tys::USIZE)?;
                let lo_le_hi = self.b.icmp(IntCC::Ule, lo, hi);
                let hi_le_len = self.b.icmp(IntCC::Ule, hi, len);
                let dest_le_len = self.b.icmp(IntCC::Ule, dest, len);
                let count = self.b.binary(BinaryOp::Isub, hi, lo);
                let rem = self.b.binary(BinaryOp::Isub, len, dest);
                let fits = self.b.icmp(IntCC::Ule, count, rem);
                let ok0 = self.b.binary(BinaryOp::Band, extra_ok, lo_le_hi);
                let ok1 = self.b.binary(BinaryOp::Band, ok0, hi_le_len);
                let ok2 = self.b.binary(BinaryOp::Band, ok1, dest_le_len);
                let ok = self.b.binary(BinaryOp::Band, ok2, fits);
                let ok_bb = self.b.create_block();
                let fail_bb = self.b.create_block();
                self.b.brif(ok, ok_bb, &[], fail_bb, &[]);
                self.b.switch_to_block(fail_bb);
                self.b.set_cold(fail_bb);
                self.emit_panic_msg(None, "copy_within range out of bounds", expr)?;
                self.b.switch_to_block(ok_bb);
                let elem_lay = self.lay(elem_ty)?;
                if elem_lay.size > 0 {
                    let zero = self.b.iconst(Type::I64, 0);
                    let nz = self.b.icmp(IntCC::Ne, count, zero);
                    let mv_bb = self.b.create_block();
                    let done_bb = self.b.create_block();
                    self.b.brif(nz, mv_bb, &[], done_bb, &[]);
                    self.b.switch_to_block(mv_bb);
                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                    let src_off = self.b.binary(BinaryOp::Imul, lo, es);
                    let src_p = self.b.cast(CastOp::Bitcast, Type::Ptr, src_off);
                    let src_ptr = self.b.binary(BinaryOp::Iadd, ptr, src_p);
                    let dst_off = self.b.binary(BinaryOp::Imul, dest, es);
                    let dst_p = self.b.cast(CastOp::Bitcast, Type::Ptr, dst_off);
                    let dst_ptr = self.b.binary(BinaryOp::Iadd, ptr, dst_p);
                    let bytes = self.b.binary(BinaryOp::Imul, count, es);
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
                return Ok(Some(V::Zst));
            }
        }
        if name == "join"
            && values.len() == 2
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.kind(values[1].1).is_ref()
            && self.world.tys.kind(ret_ty) == K::Adt
            && (self.world.prelude_def("String", true) == Some(self.world.tys.a(ret_ty))
                || self.world.prelude_def("Vec", true) == Some(self.world.tys.a(ret_ty)))
            && let Some((out_ptr_off, out_cap_off, out_len_off, Tys::U8)) = self.vec_field_offsets(ret_ty)?
            && self.alloc_import("__rust_alloc").is_some()
            && self.alloc_import("__rust_realloc").is_some()
        {
            let inner = self.world.tys.inner(values[0].1);
            let bytes = self.world.prelude_def("Vec", true) == Some(self.world.tys.a(ret_ty));
            let sep = self.world.tys.inner(values[1].1);
            let sep_pair = if bytes && sep == Tys::U8 {
                Some((self.scalar(values[1].0, values[1].1)?, self.b.iconst(Type::I64, 1)))
            } else if (bytes && self.world.tys.kind(sep) == K::Slice && self.world.tys.inner(sep) == Tys::U8) || (!bytes && sep == Tys::STR)
            {
                Some(self.pair(values[1].0, values[1].1)?)
            } else if !bytes && let Some((sp_off, _, sl_off, _)) = self.vec_field_offsets(sep)? {
                let sa = self.scalar(values[1].0, values[1].1)?;
                let sp = self.b.load(Type::Ptr, MemFlags::aligned(8), sa, sp_off as i32);
                let sl = self.b.load(Type::I64, MemFlags::aligned(8), sa, sl_off as i32);
                Some((sp, sl))
            } else {
                None
            };
            if let Some((sep_ptr, sep_len)) = sep_pair
                && let Some((sl_ptr, sl_len, elem_ty)) = self.extract_slice_pair(values[0].0, values[0].1, inner)?
            {
                let borrowed = self.world.tys.kind(elem_ty).is_ref() && {
                    let target = self.world.tys.inner(elem_ty);
                    if bytes {
                        self.world.tys.kind(target) == K::Slice && self.world.tys.inner(target) == Tys::U8
                    } else {
                        target == Tys::STR
                    }
                };
                let owned = if self.world.tys.kind(elem_ty) == K::Adt && self.world.tys.a(ret_ty) == self.world.tys.a(elem_ty) {
                    self.vec_field_offsets(elem_ty)?.filter(|&(_, _, _, ty)| ty == Tys::U8)
                } else {
                    None
                };
                let cow = !bytes && self.is_cow_str(elem_ty);
                if borrowed || owned.is_some() || cow {
                    let elem_lay = self.lay(elem_ty)?;
                    let ret_lay = self.lay(ret_ty)?;
                    let out_slot = self.slot(ret_lay.size, ret_lay.align)?;
                    let dangling = self.b.iconst(Type::Ptr, 1);
                    let zero = self.b.iconst(Type::I64, 0);
                    let one = self.b.iconst(Type::I64, 1);
                    self.b.store(MemFlags::aligned(8), dangling, out_slot, out_ptr_off as i32);
                    self.b.store(MemFlags::aligned(8), zero, out_slot, out_cap_off as i32);
                    self.b.store(MemFlags::aligned(8), zero, out_slot, out_len_off as i32);
                    let non_empty = self.b.icmp(IntCC::Ne, sl_len, zero);
                    let calc_init = self.b.create_block();
                    let calc_hdr = self.b.create_block();
                    let calc_body = self.b.create_block();
                    let alloc_bb = self.b.create_block();
                    let copy_hdr = self.b.create_block();
                    let copy_body = self.b.create_block();
                    let copy_sep = self.b.create_block();
                    let copy_elem = self.b.create_block();
                    let copy_elem_do = self.b.create_block();
                    let copy_step = self.b.create_block();
                    let finish_bb = self.b.create_block();
                    let done_bb = self.b.create_block();
                    self.b.brif(non_empty, calc_init, &[], done_bb, &[]);

                    self.b.switch_to_block(calc_init);
                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                    let sep_count = self.b.binary(BinaryOp::Isub, sl_len, one);
                    let (total_sep, overflow) = self.b.overflow(nanorust_ir::OverflowOp::Umul, sep_count, sep_len);
                    self.panic_if(overflow, "panic_const_mul_overflow", expr, &[])?;
                    let total_var = self.b.declare_var(Type::I64);
                    self.b.def_var(total_var, total_sep);
                    let ci_var = self.b.declare_var(Type::I64);
                    self.b.def_var(ci_var, zero);
                    self.b.jump(calc_hdr, &[]);

                    self.b.switch_to_block(calc_hdr);
                    let ci = self.b.use_var(ci_var);
                    let c_more = self.b.icmp(IntCC::Ult, ci, sl_len);
                    self.b.brif(c_more, calc_body, &[], alloc_bb, &[]);

                    self.b.switch_to_block(calc_body);
                    let coff = self.b.binary(BinaryOp::Imul, ci, es);
                    let coff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, coff);
                    let cel_p = self.b.binary(BinaryOp::Iadd, sl_ptr, coff_p);
                    let el_len1 = if cow {
                        self.emit_cow_str_parts(V::Mem(cel_p), elem_ty, expr)?.1
                    } else if borrowed {
                        self.b.load(Type::I64, MemFlags::aligned(8), cel_p, 8)
                    } else {
                        let (_, _, loff, _) = owned.expect("owned buffer layout");
                        self.b.load(Type::I64, MemFlags::aligned(8), cel_p, loff as i32)
                    };
                    let cur_tot = self.b.use_var(total_var);
                    let (new_tot, overflow) = self.b.overflow(nanorust_ir::OverflowOp::Uadd, cur_tot, el_len1);
                    self.panic_if(overflow, "panic_const_add_overflow", expr, &[])?;
                    self.b.def_var(total_var, new_tot);
                    let cni = self.b.binary(BinaryOp::Iadd, ci, one);
                    self.b.def_var(ci_var, cni);
                    self.b.jump(calc_hdr, &[]);

                    self.b.switch_to_block(alloc_bb);
                    let total_bytes = self.b.use_var(total_var);
                    let too_large = self.b.icmp(IntCC::Slt, total_bytes, zero);
                    self.panic_if(too_large, "panic_const_add_overflow", expr, &[])?;
                    self.emit_vec_grow(out_slot, out_ptr_off, out_cap_off, out_len_off, Tys::U8, total_bytes)?;
                    let out_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), out_slot, out_ptr_off as i32);
                    let pos_var = self.b.declare_var(Type::I64);
                    self.b.def_var(pos_var, zero);
                    let wi_var = self.b.declare_var(Type::I64);
                    self.b.def_var(wi_var, zero);
                    self.b.jump(copy_hdr, &[]);

                    self.b.switch_to_block(copy_hdr);
                    let wi = self.b.use_var(wi_var);
                    let w_more = self.b.icmp(IntCC::Ult, wi, sl_len);
                    self.b.brif(w_more, copy_body, &[], finish_bb, &[]);

                    self.b.switch_to_block(copy_body);
                    let need_sep0 = self.b.icmp(IntCC::Ne, wi, zero);
                    let sep_nz = self.b.icmp(IntCC::Ne, sep_len, zero);
                    let need_sep = self.b.binary(BinaryOp::Band, need_sep0, sep_nz);
                    self.b.brif(need_sep, copy_sep, &[], copy_elem, &[]);

                    self.b.switch_to_block(copy_sep);
                    let p_sep = self.b.use_var(pos_var);
                    let p_sep_p = self.b.cast(CastOp::Bitcast, Type::Ptr, p_sep);
                    let d_sep = self.b.binary(BinaryOp::Iadd, out_ptr, p_sep_p);
                    self.b.memcpy(d_sep, sep_ptr, sep_len);
                    let p_after_sep = self.b.binary(BinaryOp::Iadd, p_sep, sep_len);
                    self.b.def_var(pos_var, p_after_sep);
                    self.b.jump(copy_elem, &[]);

                    self.b.switch_to_block(copy_elem);
                    let woff = self.b.binary(BinaryOp::Imul, wi, es);
                    let woff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, woff);
                    let wel_p = self.b.binary(BinaryOp::Iadd, sl_ptr, woff_p);
                    let (ep, el) = if cow {
                        let (ptr, len, _) = self.emit_cow_str_parts(V::Mem(wel_p), elem_ty, expr)?;
                        (ptr, len)
                    } else if borrowed {
                        (
                            self.b.load(Type::Ptr, MemFlags::aligned(8), wel_p, 0),
                            self.b.load(Type::I64, MemFlags::aligned(8), wel_p, 8),
                        )
                    } else {
                        let (poff, _, loff, _) = owned.expect("owned buffer layout");
                        (
                            self.b.load(Type::Ptr, MemFlags::aligned(8), wel_p, poff as i32),
                            self.b.load(Type::I64, MemFlags::aligned(8), wel_p, loff as i32),
                        )
                    };
                    let ep_var = self.b.declare_var(Type::Ptr);
                    let el_var = self.b.declare_var(Type::I64);
                    self.b.def_var(ep_var, ep);
                    self.b.def_var(el_var, el);
                    let el_nz = self.b.icmp(IntCC::Ne, el, zero);
                    self.b.brif(el_nz, copy_elem_do, &[], copy_step, &[]);

                    self.b.switch_to_block(copy_elem_do);
                    let p_el = self.b.use_var(pos_var);
                    let p_el_p = self.b.cast(CastOp::Bitcast, Type::Ptr, p_el);
                    let d_el = self.b.binary(BinaryOp::Iadd, out_ptr, p_el_p);
                    let el_use = self.b.use_var(el_var);
                    let ep_use = self.b.use_var(ep_var);
                    self.b.memcpy(d_el, ep_use, el_use);
                    let p_after_el = self.b.binary(BinaryOp::Iadd, p_el, el_use);
                    self.b.def_var(pos_var, p_after_el);
                    self.b.jump(copy_step, &[]);

                    self.b.switch_to_block(copy_step);
                    let wni = self.b.binary(BinaryOp::Iadd, wi, one);
                    self.b.def_var(wi_var, wni);
                    self.b.jump(copy_hdr, &[]);

                    self.b.switch_to_block(finish_bb);
                    let final_len = self.b.use_var(pos_var);
                    self.b.store(MemFlags::aligned(8), final_len, out_slot, out_len_off as i32);
                    self.b.jump(done_bb, &[]);

                    self.b.switch_to_block(done_bb);
                    return self.canonical_owned(out_slot, ret_ty).map(Some);
                }
            }
        }
        Ok(None)
    }

    pub(super) fn emit_slice_reverse_range(&mut self, ptr: Value, start: Value, end: Value, elem_size: u64, elem_align: u32) -> R<()> {
        let one = self.b.iconst(Type::I64, 1);
        let es = self.b.iconst(Type::I64, elem_size as u128);
        let tmp = self.slot(elem_size, elem_align.max(1))?;
        let lo_var = self.b.declare_var(Type::I64);
        let hi_var = self.b.declare_var(Type::I64);
        self.b.def_var(lo_var, start);
        self.b.def_var(hi_var, end);
        let hdr = self.b.create_block();
        let body = self.b.create_block();
        let done = self.b.create_block();
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(hdr);
        let lo = self.b.use_var(lo_var);
        let hi = self.b.use_var(hi_var);
        let lo_p1 = self.b.binary(BinaryOp::Iadd, lo, one);
        let more = self.b.icmp(IntCC::Ult, lo_p1, hi);
        self.b.brif(more, body, &[], done, &[]);
        self.b.switch_to_block(body);
        let hi_m1 = self.b.binary(BinaryOp::Isub, hi, one);
        let lo_off = self.b.binary(BinaryOp::Imul, lo, es);
        let lo_p = self.b.cast(CastOp::Bitcast, Type::Ptr, lo_off);
        let p_lo = self.b.binary(BinaryOp::Iadd, ptr, lo_p);
        let hi_off = self.b.binary(BinaryOp::Imul, hi_m1, es);
        let hi_p = self.b.cast(CastOp::Bitcast, Type::Ptr, hi_off);
        let p_hi = self.b.binary(BinaryOp::Iadd, ptr, hi_p);
        self.b.memcpy(tmp, p_lo, es);
        self.b.memcpy(p_lo, p_hi, es);
        self.b.memcpy(p_hi, tmp, es);
        self.b.def_var(lo_var, lo_p1);
        self.b.def_var(hi_var, hi_m1);
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(done);
        Ok(())
    }

    pub(super) fn try_lower_display_to_string(&mut self, recv: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let target_ty = self.world.tys.inner(recv.1);
        if matches!(self.world.tys.kind(target_ty), K::Str | K::Slice) {
            return Ok(None);
        }
        let Some(display_trait) = self.world.path_def("core::fmt::Display") else {
            return Ok(None);
        };
        let Some(fmt_method) = self.world.trait_method(display_trait, "fmt") else {
            return Ok(None);
        };
        let is_direct_dyn = self.world.tys.kind(target_ty) == K::Dyn
            && self
                .world
                .dyn_principal_trait(self.world.tys.a(target_ty))
                .is_some_and(|(p, _)| matches!(self.world.path_small(p).as_str(), "core::fmt::Display" | "core::error::Error"));
        if self.world.tys.kind(target_ty) == K::Dyn && !is_direct_dyn {
            return Ok(None);
        }
        let is_box_dyn_err = self.world.tys.kind(target_ty) == K::Adt
            && self.world.lang_def("owned_box") == Some(self.world.tys.a(target_ty))
            && self.world.tys.args_of(target_ty).first().copied().is_some_and(|bi| {
                self.world.tys.kind(bi) == K::Dyn
                    && self
                        .world
                        .dyn_principal_trait(self.world.tys.a(bi))
                        .is_some_and(|(p, _)| self.world.path_small(p) == "core::error::Error")
            });
        let direct_impl = if is_box_dyn_err || is_direct_dyn || self.is_case_iter(target_ty) {
            None
        } else {
            let Some((impl_fn, rlist)) = self.world.resolve_trait_call(fmt_method, &[target_ty]) else {
                return Ok(None);
            };
            let rargs = self.world.tys.tuple(&rlist);
            if self.world.ext.def_src.contains_key(&impl_fn)
                && !(self.ctx.allow_cold_mono && self.world.def_node[impl_fn as usize] != NONE)
                && self.world.ext_mono(impl_fn, rargs).is_none()
            {
                return Ok(None);
            }
            Some((impl_fn, rargs))
        };
        let Some(write_fn) = self.world.path_def("core::fmt::write") else {
            return Ok(None);
        };
        let Some(fmt_def) = self.world.path_def("core::fmt::Formatter") else {
            return Ok(None);
        };
        let Some(fmt_err_def) = self.world.path_def("core::fmt::Error") else {
            return Ok(None);
        };
        let Some(result_def) = self.world.prelude_def("Result", true) else {
            return Ok(None);
        };
        let Some((ptr_off, cap_off, len_off, _)) = self.vec_field_offsets(ret_ty)? else {
            return Ok(None);
        };
        let Some(vtable_id) = self.string_fmt_write_vtable(ret_ty, write_fn, expr)? else {
            return Ok(None);
        };
        let fmt_ty = self.world.tys.adt(fmt_def, &[]);
        let Some((opts_off, opts_ty)) = self.adt_field_by_name(fmt_ty, "options")? else {
            return Ok(None);
        };
        let Some((buf_off, _)) = self.adt_field_by_name(fmt_ty, "buf")? else {
            return Ok(None);
        };
        let Some((flags_off, _)) = self.adt_field_by_name(opts_ty, "flags")? else {
            return Ok(None);
        };
        let Some((width_off, _)) = self.adt_field_by_name(opts_ty, "width")? else {
            return Ok(None);
        };
        let Some((prec_off, _)) = self.adt_field_by_name(opts_ty, "precision")? else {
            return Ok(None);
        };
        let ret_lay = self.lay(ret_ty)?;
        let buf_slot = self.slot(ret_lay.size, ret_lay.align)?;
        let dangling = self.b.iconst(Type::Ptr, 1);
        let zero64 = self.b.iconst(Type::I64, 0);
        self.b.store(MemFlags::aligned(8), dangling, buf_slot, ptr_off as i32);
        self.b.store(MemFlags::aligned(8), zero64, buf_slot, cap_off as i32);
        self.b.store(MemFlags::aligned(8), zero64, buf_slot, len_off as i32);

        let fmt_lay = self.lay(fmt_ty)?;
        let fmt_slot = self.slot(fmt_lay.size, fmt_lay.align)?;
        let flags_v = self.b.iconst(Type::I32, 0x6000_0020);
        let zero16 = self.b.iconst(Type::I16, 0);
        self.b.store(MemFlags::aligned(4), flags_v, fmt_slot, (opts_off + flags_off) as i32);
        self.b.store(MemFlags::aligned(2), zero16, fmt_slot, (opts_off + width_off) as i32);
        self.b.store(MemFlags::aligned(2), zero16, fmt_slot, (opts_off + prec_off) as i32);
        let vtable_ptr = self.b.data_addr(vtable_id, 0);
        self.b.store(MemFlags::aligned(8), buf_slot, fmt_slot, buf_off as i32);
        self.b.store(MemFlags::aligned(8), vtable_ptr, fmt_slot, (buf_off + 8) as i32);

        let fmt_mut_ty = self.world.tys.reference(fmt_ty, true);
        let fmt_err_ty = self.world.tys.adt(fmt_err_def, &[]);
        let res_ty = self.world.tys.adt(result_def, &[Tys::UNIT, fmt_err_ty]);
        let res = if self.is_case_iter(target_ty) {
            let Some(v) = self.case_display(recv, (V::Scalar(fmt_slot), fmt_mut_ty), res_ty, expr)? else {
                return Ok(None);
            };
            v
        } else if let Some((impl_fn, rargs)) = direct_impl {
            let abi = self.abi_for(impl_fn, rargs, expr)?;
            self.call_args(&abi, &[recv, (V::Scalar(fmt_slot), fmt_mut_ty)], res_ty)?
        } else if is_direct_dyn {
            self.lower_dyn_method_call(fmt_method, Tys::UNIT, &[recv, (V::Scalar(fmt_slot), fmt_mut_ty)], res_ty, expr)?
        } else if let Some(v) = self.try_lower_box_dyn_error_fmt(fmt_method, recv, (V::Scalar(fmt_slot), fmt_mut_ty), res_ty, expr)? {
            v
        } else {
            return Ok(None);
        };
        if !self.dead()
            && let Some(err_v) = self.adt_variant_by_name(result_def, "Err")
        {
            let res_p = self.spill(res, res_ty)?;
            if let Some(is_err) = self.variant_test(res_p, res_ty, err_v)? {
                let err_bb = self.b.create_block();
                let ok_bb = self.b.create_block();
                self.b.brif(is_err, err_bb, &[], ok_bb, &[]);
                self.b.switch_to_block(err_bb);
                self.b.set_cold(err_bb);
                self.emit_panic_msg(None, "a Display implementation returned an error unexpectedly", expr)?;
                self.b.switch_to_block(ok_bb);
            }
        }
        self.canonical_owned(buf_slot, ret_ty).map(Some)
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
        if let Some(vtable_id) = self.custom_fmt_write_vtable(w_inner, write_fn, expr)? {
            let w_ptr = self.scalar(w_val, w_ty)?;
            let vtable_ptr = self.b.data_addr(vtable_id, 0);
            let write_abi = self.abi_for(write_fn, Tys::UNIT, expr)?;
            let dyn_ty = self.world.tys.tuple(&[Tys::USIZE, Tys::USIZE]);
            let out = self.call_args(&write_abi, &[(V::Pair(w_ptr, vtable_ptr), dyn_ty), (arguments, args_ty)], ret_ty)?;
            return Ok(Some(out));
        }
        Ok(None)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn try_lower_io_write_fmt(
        &mut self,
        w_val: V,
        w_ty: Ty,
        w_inner: Ty,
        arguments: V,
        args_ty: Ty,
        ret_ty: Ty,
        expr: u32,
    ) -> R<Option<V>> {
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Result", true) != Some(self.world.tys.a(ret_ty)) {
            return Ok(None);
        }
        let Some(str_def) = self.world.prelude_def("String", true) else {
            return Ok(None);
        };
        let str_ty = self.world.tys.adt(str_def, &[]);
        let Some((ptr_off, cap_off, len_off, _)) = self.vec_field_offsets(str_ty)? else {
            return Ok(None);
        };
        let Some(write_fn) = self.world.path_def("core::fmt::write") else {
            return Ok(None);
        };
        let Some(vtable_id) = self.string_fmt_write_vtable(str_ty, write_fn, expr)? else {
            return Ok(None);
        };
        let Some(fmt_err_def) = self.world.path_def("core::fmt::Error") else {
            return Ok(None);
        };
        let Some(result_def) = self.world.prelude_def("Result", true) else {
            return Ok(None);
        };
        let str_lay = self.lay(str_ty)?;
        let buf_slot = self.slot(str_lay.size, str_lay.align)?;
        let dangling = self.b.iconst(Type::Ptr, 1);
        let zero64 = self.b.iconst(Type::I64, 0);
        self.b.store(MemFlags::aligned(8), dangling, buf_slot, ptr_off as i32);
        self.b.store(MemFlags::aligned(8), zero64, buf_slot, cap_off as i32);
        self.b.store(MemFlags::aligned(8), zero64, buf_slot, len_off as i32);
        let vtable_ptr = self.b.data_addr(vtable_id, 0);
        let write_abi = self.abi_for(write_fn, Tys::UNIT, expr)?;
        let dyn_ty = self.world.tys.tuple(&[Tys::USIZE, Tys::USIZE]);
        let fmt_err_ty = self.world.tys.adt(fmt_err_def, &[]);
        let fmt_res_ty = self.world.tys.adt(result_def, &[Tys::UNIT, fmt_err_ty]);
        let _ = self.call_args(
            &write_abi,
            &[(V::Pair(buf_slot, vtable_ptr), dyn_ty), (arguments, args_ty)],
            fmt_res_ty,
        )?;
        let dptr = self.b.load(Type::Ptr, MemFlags::aligned(8), buf_slot, ptr_off as i32);
        let dlen = self.b.load(Type::I64, MemFlags::aligned(8), buf_slot, len_off as i32);
        let res = self.emit_io_write_all(w_val, w_ty, w_inner, dptr, dlen, ret_ty, expr)?;
        if let Some(res_v) = res {
            let res_p = self.spill(res_v, ret_ty)?;
            self.drop_glue(buf_slot, str_ty, None)?;
            return self.read(res_p, ret_ty).map(Some);
        }
        self.drop_glue(buf_slot, str_ty, None)?;
        Ok(None)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn emit_io_write_all(
        &mut self,
        w_val: V,
        w_ty: Ty,
        w_inner: Ty,
        buf_ptr: Value,
        buf_len: Value,
        ret_ty: Ty,
        expr: u32,
    ) -> R<Option<V>> {
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Result", true) != Some(self.world.tys.a(ret_ty)) {
            return Ok(None);
        }
        let res_def = self.world.tys.a(ret_ty);
        if self.world.tys.args_of(ret_ty).len() != 2 {
            return Ok(None);
        }
        let err_ty = self.world.tys.arg(ret_ty, 1);
        let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
            return Ok(None);
        };
        let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
            return Ok(None);
        };
        let io_write_trait = self
            .world
            .path_def("std::io::Write")
            .or_else(|| self.world.path_def("core::io::write::Write"));
        let Some(io_write_trait) = io_write_trait else {
            return Ok(None);
        };
        let Some(write_method) = self.world.trait_method(io_write_trait, "write") else {
            return Ok(None);
        };
        let bytes_sl = self.world.tys.slice(Tys::U8);
        let bytes_ref_ty = self.world.tys.reference(bytes_sl, false);
        let write_ret_ty = self.world.tys.adt(res_def, &[Tys::USIZE, err_ty]);
        if self.world.tys.kind(w_inner) == K::RefMut {
            let target = self.world.tys.inner(w_inner);
            let slot = self.scalar(w_val, w_ty)?;
            let writer = self.read(Place::Mem(slot, None), w_inner)?;
            if target == bytes_sl {
                let (ptr, len) = self.pair(writer, w_inner)?;
                let fits = self.b.icmp(IntCC::Ule, buf_len, len);
                let count = self.b.select(fits, buf_len, len);
                self.b.memcpy(ptr, buf_ptr, count);
                let advance = self.b.cast(CastOp::Bitcast, Type::Ptr, count);
                let tail = self.b.binary(BinaryOp::Iadd, ptr, advance);
                let left = self.b.binary(BinaryOp::Isub, len, count);
                self.store(Place::Mem(slot, None), V::Pair(tail, left), w_inner)?;
                let dest = self.dest(ret_ty)?.ok_or(Error::Unsupported("slice write result", expr))?;
                let success = self.b.create_block();
                let fail = self.b.create_block();
                let done = self.b.create_block();
                self.b.brif(fits, success, &[], fail, &[]);
                self.b.switch_to_block(success);
                let ok = self.construct(ret_ty, ok_v, &[V::Zst])?;
                self.store(dest, ok, ret_ty)?;
                self.b.jump(done, &[]);
                self.b.switch_to_block(fail);
                let error = self.simple_io_error("WriteZero", expr)?;
                let err = self.construct(ret_ty, err_v, &[error])?;
                self.store(dest, err, ret_ty)?;
                self.b.jump(done, &[]);
                self.b.switch_to_block(done);
                return self.read(dest, ret_ty).map(Some);
            }
            if let Some(method) = self.world.trait_method(io_write_trait, "write_all")
                && let Some((def, args)) = self.io_trait_impl(method, target)
                && def != method
            {
                let abi = self.abi_for(def, args, expr)?;
                let args = [(writer, w_inner), (V::Pair(buf_ptr, buf_len), bytes_ref_ty)];
                return self.call_args(&abi, &args, ret_ty).map(Some);
            }
            return self.emit_io_write_all(writer, w_inner, target, buf_ptr, buf_len, ret_ty, expr);
        }
        if self.world.tys.kind(w_inner) == K::Adt
            && self.world.prelude_def("Vec", true) == Some(self.world.tys.a(w_inner))
            && let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(w_inner)?
            && elem_ty == Tys::U8
        {
            let addr = self.scalar(w_val, w_ty)?;
            if self.emit_vec_grow(addr, ptr_off, cap_off, len_off, elem_ty, buf_len)? {
                let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
                let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
                let zero = self.b.iconst(Type::I64, 0);
                let nz = self.b.icmp(IntCC::Ne, buf_len, zero);
                let cp_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(nz, cp_bb, &[], done_bb, &[]);
                self.b.switch_to_block(cp_bb);
                let lp = self.b.cast(CastOp::Bitcast, Type::Ptr, len);
                let dst = self.b.binary(BinaryOp::Iadd, ptr, lp);
                self.b.memcpy(dst, buf_ptr, buf_len);
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(done_bb);
                let new_len = self.b.binary(BinaryOp::Iadd, len, buf_len);
                self.b.store(MemFlags::aligned(8), new_len, addr, len_off as i32);
                return self.construct(ret_ty, ok_v, &[V::Zst]).map(Some);
            }
        }
        if self.world.tys.kind(w_inner) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(w_inner)).as_str(),
                "alloc::io::buffered::bufwriter::BufWriter" | "alloc::io::buffered::linewriter::LineWriter"
            )
            && let Some((inner_off, inner_ty)) = self.field_offset_by_name(w_inner, "inner")?
        {
            let addr = self.scalar(w_val, w_ty)?;
            let ip = self.ptr_add(addr, inner_off);
            let iref = self.world.tys.reference(inner_ty, true);
            return self.emit_io_write_all(V::Scalar(ip), iref, inner_ty, buf_ptr, buf_len, ret_ty, expr);
        }
        if self.world.tys.kind(w_inner) == K::Dyn
            && let Some(method) = self.world.trait_method(io_write_trait, "write_all")
        {
            let dyn_vals = [(w_val, w_ty), (V::Pair(buf_ptr, buf_len), bytes_ref_ty)];
            return self.lower_dyn_method_call(method, Tys::UNIT, &dyn_vals, ret_ty, expr).map(Some);
        }
        let Some((impl_fn, rargs)) = self.io_trait_impl(write_method, w_inner) else {
            return Ok(None);
        };
        let write_abi = self.abi_for(impl_fn, rargs, expr)?;
        let ptr_var = self.b.declare_var(Type::Ptr);
        let rem_var = self.b.declare_var(Type::I64);
        self.b.def_var(ptr_var, buf_ptr);
        self.b.def_var(rem_var, buf_len);
        let dest = self.dest(ret_ty)?;
        let hdr = self.b.create_block();
        let body = self.b.create_block();
        let ok_step = self.b.create_block();
        let err_step = self.b.create_block();
        let done_ok = self.b.create_block();
        let join = self.b.create_block();
        let zero64 = self.b.iconst(Type::I64, 0);
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(hdr);
        let rem = self.b.use_var(rem_var);
        let has_more = self.b.icmp(IntCC::Ne, rem, zero64);
        self.b.brif(has_more, body, &[], done_ok, &[]);
        self.b.switch_to_block(body);
        let cur_p = self.b.use_var(ptr_var);
        let wres = self.call_args(&write_abi, &[(w_val, w_ty), (V::Pair(cur_p, rem), bytes_ref_ty)], write_ret_ty)?;
        let wres_p = self.spill(wres, write_ret_ty)?;
        if let Some(is_ok) = self.variant_test(wres_p, write_ret_ty, ok_v)? {
            self.b.brif(is_ok, ok_step, &[], err_step, &[]);
        } else {
            self.b.jump(ok_step, &[]);
        }
        self.b.switch_to_block(ok_step);
        let np = self.project_field_any(wres_p, write_ret_ty, ok_v, 0, expr)?;
        let nv = self.read(np, Tys::USIZE)?;
        let n = self.scalar(nv, Tys::USIZE)?;
        let is_zero = self.b.icmp(IntCC::Eq, n, zero64);
        let zero_bb = self.b.create_block();
        let check_bb = self.b.create_block();
        let adv_bb = self.b.create_block();
        let invalid_bb = self.b.create_block();
        self.b.brif(is_zero, zero_bb, &[], check_bb, &[]);
        self.b.switch_to_block(zero_bb);
        let write_zero = self.simple_io_error("WriteZero", expr)?;
        let failed = self.construct(ret_ty, err_v, &[write_zero])?;
        if let Some(d) = dest {
            self.store(d, failed, ret_ty)?;
        }
        self.b.jump(join, &[]);
        self.b.switch_to_block(check_bb);
        let valid = self.b.icmp(IntCC::Ule, n, rem);
        self.b.brif(valid, adv_bb, &[], invalid_bb, &[]);
        self.b.switch_to_block(invalid_bb);
        self.emit_panic_msg(None, "writer reported more bytes than supplied", expr)?;
        self.b.switch_to_block(adv_bb);
        let n_p = self.b.cast(CastOp::Bitcast, Type::Ptr, n);
        let next_p = self.b.binary(BinaryOp::Iadd, cur_p, n_p);
        let next_rem = self.b.binary(BinaryOp::Isub, rem, n);
        self.b.def_var(ptr_var, next_p);
        self.b.def_var(rem_var, next_rem);
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(err_step);
        let ep = self.project_field_any(wres_p, write_ret_ty, err_v, 0, expr)?;
        let error = self.place_addr(ep, err_ty, expr)?;
        let interrupted = self.io_error_interrupted(error, err_ty, expr)?;
        let retry = self.b.create_block();
        let propagate = self.b.create_block();
        self.b.brif(interrupted, retry, &[], propagate, &[]);
        self.b.switch_to_block(retry);
        let pad = self.cleanup_pad()?;
        self.drop_glue(error, err_ty, pad)?;
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(propagate);
        let ev = self.read(ep, err_ty)?;
        let out_err = self.construct(ret_ty, err_v, &[ev])?;
        if let Some(d) = dest {
            self.store(d, out_err, ret_ty)?;
        }
        self.b.jump(join, &[]);
        self.b.switch_to_block(done_ok);
        let out_ok = self.construct(ret_ty, ok_v, &[V::Zst])?;
        if let Some(d) = dest {
            self.store(d, out_ok, ret_ty)?;
        }
        self.b.jump(join, &[]);
        self.b.switch_to_block(join);
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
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
            self.module.funcs[write_str_id].body = Some(tb.finish());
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
            self.module.funcs[write_char_id].body = Some(tb.finish());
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
            self.module.funcs[write_fmt_id].body = Some(tb.finish());
        }
        self.ctx.vtables.insert(key, data_id);
        Ok(Some(data_id))
    }

    fn custom_fmt_write_vtable(&mut self, writer_ty: Ty, write_fn: u32, expr: u32) -> R<Option<nanorust_ir::DataId>> {
        let Some(write_trait) = self.world.path_def("core::fmt::Write") else {
            return Ok(None);
        };
        let key = (writer_ty, write_trait);
        if let Some(&id) = self.ctx.vtables.get(&key) {
            return Ok(Some(id));
        }
        let Some(ws_method) = self.world.trait_method(write_trait, "write_str") else {
            return Ok(None);
        };
        let Some((ws_impl, ws_args)) = self.world.resolve_trait_call(ws_method, &[writer_ty]) else {
            return Ok(None);
        };
        let ws_tuple = self.world.tys.tuple(&ws_args);
        if self.world.ext.def_src.contains_key(&ws_impl)
            && !(self.ctx.allow_cold_mono && self.world.def_node[ws_impl as usize] != NONE)
            && self.world.ext_mono(ws_impl, ws_tuple).is_none()
        {
            return Ok(None);
        }
        let ws_abi = self.abi_for(ws_impl, ws_tuple, expr)?;
        let write_abi = self.abi_for(write_fn, Tys::UNIT, expr)?;
        let ret_ir = write_abi.sig.return_types();
        if ret_ir.len() != 1 || write_abi.sig.params.len() != 4 {
            return Ok(None);
        }
        let ret_ty_ir = ret_ir[0];
        if ws_abi.sig.params.len() != 3 || ws_abi.sig.return_types() != [ret_ty_ir] {
            return Ok(None);
        }
        let args_p0 = write_abi.sig.params[2].ty;
        let args_p1 = write_abi.sig.params[3].ty;
        let h = self.stable_ty_hash(writer_ty);
        let write_str_id = ws_abi.func;
        let write_char_sig = Signature::new(&[Type::Ptr, Type::I32], &[ret_ty_ir]);
        let write_char_id = self.ctx.get_or_declare_func(
            self.module,
            &format!("__front_custom_fmt_wc_{h:016x}"),
            write_char_sig.clone(),
            Linkage::Local,
            Visibility::Default,
        );
        if self.module.func(write_char_id).body.is_none() {
            let mut tb = FunctionBuilder::new(&write_char_sig);
            let entry = tb.entry_block();
            let ps = tb.block_params(entry).to_vec();
            let (w_addr, ch) = (ps[0], ps[1]);
            let buf_slot = tb.create_slot(4, 1);
            let dst = tb.stack_addr(buf_slot, 0);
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
            let len_var = tb.declare_var(Type::I64);
            let lt1 = tb.icmp(IntCC::Ult, ch, lim1);
            tb.brif(lt1, b1, &[], c2, &[]);
            tb.switch_to_block(b1);
            let byte0 = tb.cast(CastOp::Trunc, Type::I8, ch);
            tb.store(MemFlags::aligned(1), byte0, dst, 0);
            let one64 = tb.iconst(Type::I64, 1);
            tb.def_var(len_var, one64);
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
            tb.def_var(len_var, two64);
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
            tb.def_var(len_var, three64);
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
            tb.def_var(len_var, four64);
            tb.jump(done, &[]);
            tb.switch_to_block(done);
            let slen = tb.use_var(len_var);
            let res = tb.call(write_str_id, &[w_addr, dst, slen], &[ret_ty_ir]).to_vec();
            tb.ret(&res);
            self.module.funcs[write_char_id].body = Some(tb.finish());
        }
        let write_fmt_sig = Signature::new(&[Type::Ptr, args_p0, args_p1], &[ret_ty_ir]);
        let write_fmt_id = self.ctx.get_or_declare_func(
            self.module,
            &format!("__front_custom_fmt_wf_{h:016x}"),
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
        let lay = self.lay(writer_ty)?;
        let mut bytes = vec![0u8; (3 + methods.len()) * 8];
        bytes[8..16].copy_from_slice(&lay.size.to_le_bytes());
        bytes[16..24].copy_from_slice(&(lay.align as u64).to_le_bytes());
        let data_id = self.module.declare_data(Data {
            name: format!("__front_vtable_fmt_write_{h:016x}"),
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
            self.module.funcs[write_fmt_id].body = Some(tb.finish());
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
        let name = format!("__front_fmt_str_ref_{:016x}", self.stable_def_hash(trait_def));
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
            self.module.funcs[thunk_id].body = Some(tb.finish());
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
        let name = format!("__front_fmt_string_{:016x}", self.stable_def_hash(trait_def));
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
            self.module.funcs[thunk_id].body = Some(tb.finish());
        }
        Ok(Some(self.b.func_addr(thunk_id)))
    }

    pub(super) fn fmt_cow_str_thunk(&mut self, cow_ty: Ty, fmt_method: u32, trait_def: u32, node: u32) -> R<Option<Value>> {
        let cow_def = self.world.tys.a(cow_ty);
        self.world.load_adt(cow_def);
        let (Some(bor_v), Some(_own_v)) = (
            self.adt_variant_by_name(cow_def, "Borrowed"),
            self.adt_variant_by_name(cow_def, "Owned"),
        ) else {
            return Ok(None);
        };
        let (_, bor_ftys) = self.field_layout(cow_ty, bor_v)?;
        if bor_ftys.len() != 1 || !self.world.tys.kind(bor_ftys[0]).is_ref() || self.world.tys.inner(bor_ftys[0]) != Tys::STR {
            return Ok(None);
        }
        let str_args = self.world.tys.tuple(&[Tys::STR]);
        let str_abi = self.abi_for(fmt_method, str_args, node)?;
        let ret_ir = str_abi.sig.return_types();
        if str_abi.sig.params.len() != 3 || ret_ir.len() != 1 {
            return Ok(None);
        }
        let tsig = Signature::new(&[Type::Ptr, Type::Ptr], &ret_ir);
        let name = format!("__front_fmt_cow_str_{:016x}", self.stable_def_hash(trait_def));
        let thunk_id = self
            .ctx
            .get_or_declare_func(self.module, &name, tsig.clone(), Linkage::Local, Visibility::Default);
        if self.module.func(thunk_id).body.is_none() {
            let cow_ref_ty = self.world.tys.reference(cow_ty, false);
            let saved_b = std::mem::replace(&mut self.b, FunctionBuilder::new(&tsig));
            let entry = self.b.entry_block();
            let ps = self.b.block_params(entry).to_vec();
            let extracted = self.extract_slice_pair(V::Scalar(ps[0]), cow_ref_ty, cow_ty);
            match extracted {
                Ok(Some((data, len, _))) => {
                    let res = self.b.call(str_abi.func, &[data, len, ps[1]], &ret_ir).to_vec();
                    self.b.ret(&res);
                    let finished = std::mem::replace(&mut self.b, saved_b).finish();
                    self.module.funcs[thunk_id].body = Some(finished);
                }
                Ok(None) => {
                    self.b = saved_b;
                    return Ok(None);
                }
                Err(e) => {
                    self.b = saved_b;
                    return Err(e);
                }
            }
        }
        Ok(Some(self.b.func_addr(thunk_id)))
    }

    fn is_read_bytes(&self, ty: Ty) -> bool {
        self.world.tys.kind(ty) == K::Adt && self.world.path_eq(self.world.tys.a(ty), "alloc::io::util::Bytes")
    }

    #[inline(never)]
    fn emit_read_byte(&mut self, addr: Value, ty: Ty, ret_ty: Ty, (some, none): (u32, u32), expr: u32) -> R<Option<V>> {
        let Some((offset, inner)) = self.field_offset_by_name(ty, "inner")? else {
            return Ok(None);
        };
        let reader = self.world.tys.reference(inner, true);
        let item = self.world.tys.arg(ret_ty, 0);
        if !self.can_emit_io_read_chunk(reader)?
            || self.world.tys.kind(item) != K::Adt
            || self.world.prelude_def("Result", true) != Some(self.world.tys.a(item))
            || self.world.tys.arg(item, 0) != Tys::U8
        {
            return Ok(None);
        }
        let result = self.world.tys.a(item);
        let err_ty = self.world.tys.arg(item, 1);
        let read_ty = self.world.tys.adt(result, &[Tys::USIZE, err_ty]);
        let ok = self
            .adt_variant_by_name(result, "Ok")
            .ok_or(Error::Unsupported("Result::Ok", expr))?;
        let err = self
            .adt_variant_by_name(result, "Err")
            .ok_or(Error::Unsupported("Result::Err", expr))?;
        let dest = self.dest(ret_ty)?.ok_or(Error::Unsupported("read byte result", expr))?;
        let ptr = self.ptr_add(addr, offset);
        let buf = self.slot(1, 1)?;
        let one = self.b.iconst(Type::I64, 1);
        let step = self.b.create_block();
        let success = self.b.create_block();
        let failure = self.b.create_block();
        let retry = self.b.create_block();
        let propagate = self.b.create_block();
        let eof = self.b.create_block();
        let byte = self.b.create_block();
        let done = self.b.create_block();
        self.b.jump(step, &[]);
        self.b.switch_to_block(step);
        let read = self
            .emit_io_read_chunk(V::Scalar(ptr), reader, buf, one, read_ty, expr)?
            .ok_or(Error::Unsupported("read byte implementation", expr))?;
        let place = self.spill(read, read_ty)?;
        let is_ok = self
            .variant_test(place, read_ty, ok)?
            .ok_or(Error::Unsupported("read byte result tag", expr))?;
        self.b.brif(is_ok, success, &[], failure, &[]);
        self.b.switch_to_block(failure);
        let ep = self.project_field_any(place, read_ty, err, 0, expr)?;
        let error = self.place_addr(ep, err_ty, expr)?;
        let interrupted = self.io_error_interrupted(error, err_ty, expr)?;
        self.b.brif(interrupted, retry, &[], propagate, &[]);
        self.b.switch_to_block(retry);
        let pad = self.cleanup_pad()?;
        self.drop_glue(error, err_ty, pad)?;
        self.b.jump(step, &[]);
        self.b.switch_to_block(propagate);
        let ev = self.read(ep, err_ty)?;
        let failed = self.construct(item, err, &[ev])?;
        let wrapped = self.construct(ret_ty, some, &[failed])?;
        self.store(dest, wrapped, ret_ty)?;
        self.b.jump(done, &[]);
        self.b.switch_to_block(success);
        let np = self.project_field_any(place, read_ty, ok, 0, expr)?;
        let nv = self.read(np, Tys::USIZE)?;
        let n = self.scalar(nv, Tys::USIZE)?;
        let got_byte = self.b.icmp(IntCC::Eq, n, one);
        self.b.brif(got_byte, byte, &[], eof, &[]);
        self.b.switch_to_block(eof);
        let end = self.construct(ret_ty, none, &[])?;
        self.store(dest, end, ret_ty)?;
        self.b.jump(done, &[]);
        self.b.switch_to_block(byte);
        let value = self.b.load(Type::I8, MemFlags::aligned(1), buf, 0);
        let payload = self.construct(item, ok, &[V::Scalar(value)])?;
        let present = self.construct(ret_ty, some, &[payload])?;
        self.store(dest, present, ret_ty)?;
        self.b.jump(done, &[]);
        self.b.switch_to_block(done);
        self.read(dest, ret_ty).map(Some)
    }

    fn can_emit_io_read_chunk(&mut self, r_ty: Ty) -> R<bool> {
        if !self.world.tys.kind(r_ty).is_ref() {
            return Ok(false);
        }
        let r_inner = self.world.tys.inner(r_ty);
        if self.world.tys.kind(r_inner) == K::RefMut {
            return self.can_emit_io_read_chunk(r_inner);
        }
        if self.world.tys.kind(r_inner) == K::Ref
            && self.world.tys.kind(self.world.tys.inner(r_inner)) == K::Slice
            && self.world.tys.inner(self.world.tys.inner(r_inner)) == Tys::U8
        {
            return Ok(true);
        }
        if self.world.tys.kind(r_inner) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(r_inner)).as_str(),
                "core::io::util::Chain" | "alloc::io::read::Chain" | "std::io::util::Chain"
            )
            && let Some((_, f_ty)) = self.field_offset_by_name(r_inner, "first")?
            && let Some((_, s_ty)) = self.field_offset_by_name(r_inner, "second")?
            && self.field_offset_by_name(r_inner, "done_first")?.is_some()
        {
            let f_ref = if self.world.tys.kind(f_ty) == K::RefMut {
                f_ty
            } else {
                self.world.tys.reference(f_ty, true)
            };
            let s_ref = if self.world.tys.kind(s_ty) == K::RefMut {
                s_ty
            } else {
                self.world.tys.reference(s_ty, true)
            };
            return Ok(self.can_emit_io_read_chunk(f_ref)? && self.can_emit_io_read_chunk(s_ref)?);
        }
        if self.world.tys.kind(r_inner) == K::Adt && self.world.path_eq(self.world.tys.a(r_inner), "core::io::cursor::Cursor") {
            return Ok(true);
        }
        if self.world.tys.kind(r_inner) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(r_inner)).as_str(),
                "core::io::util::Take" | "alloc::io::read::Take"
            )
            && let Some((_, inner_ty)) = self.field_offset_by_name(r_inner, "inner")?
            && self.field_offset_by_name(r_inner, "limit")?.is_some()
        {
            let sub_ty = if self.world.tys.kind(inner_ty) == K::RefMut {
                inner_ty
            } else {
                self.world.tys.reference(inner_ty, true)
            };
            return self.can_emit_io_read_chunk(sub_ty);
        }
        if let Some((_, _, _, _, inner_ty)) = self.buf_reader_offsets(r_inner)? {
            let sub_ty = if self.world.tys.kind(inner_ty) == K::RefMut {
                inner_ty
            } else {
                self.world.tys.reference(inner_ty, true)
            };
            return self.can_emit_io_read_chunk(sub_ty);
        }
        let io_read_trait = self
            .world
            .path_def("std::io::Read")
            .or_else(|| self.world.path_def("alloc::io::read::Read"));
        let Some(io_read_trait) = io_read_trait else {
            return Ok(false);
        };
        let Some(read_method) = self.world.trait_method(io_read_trait, "read") else {
            return Ok(false);
        };
        if self.world.tys.kind(r_inner) == K::Dyn {
            return Ok(true);
        }
        if self.world.tys.kind(r_inner) == K::Adt
            && self.world.prelude_def("Box", true) == Some(self.world.tys.a(r_inner))
            && let Some(&box_inner) = self.world.tys.args_of(r_inner).first()
            && self.world.tys.kind(box_inner) == K::Dyn
        {
            return Ok(true);
        }
        let fd_inner = if self.world.tys.kind(r_inner).is_ref() {
            self.world.tys.inner(r_inner)
        } else {
            r_inner
        };
        if self.world.tys.kind(fd_inner) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(fd_inner)).as_str(),
                "std::fs::File"
                    | "std::io::pipe::PipeReader"
                    | "std::net::tcp::TcpStream"
                    | "std::os::unix::net::stream::UnixStream"
                    | "std::process::ChildStdout"
                    | "std::process::ChildStderr"
                    | "std::io::stdio::StdinLock"
                    | "std::io::stdio::Stdin"
            )
        {
            return Ok(true);
        }
        Ok(self.io_trait_impl(read_method, r_inner).is_some())
    }

    fn emit_io_rewind(&mut self, recv: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let recv_ty = recv.1;
        if self.world.tys.kind(recv_ty) != K::RefMut {
            return Ok(None);
        }
        let res_def = self.world.tys.a(ret_ty);
        let err_ty = self.world.tys.arg(ret_ty, 1);
        let (Some(ok_v), Some(err_v)) = (self.adt_variant_by_name(res_def, "Ok"), self.adt_variant_by_name(res_def, "Err")) else {
            return Ok(None);
        };
        let mut f_inner = self.world.tys.inner(recv_ty);
        let mut f_ptr = self.scalar(recv.0, recv_ty)?;
        while self.world.tys.kind(f_inner) == K::RefMut {
            f_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), f_ptr, 0);
            f_inner = self.world.tys.inner(f_inner);
        }
        if self.world.tys.kind(f_inner) == K::Adt
            && self.world.prelude_def("Box", true) == Some(self.world.tys.a(f_inner))
            && let Some(&box_inner) = self.world.tys.args_of(f_inner).first()
            && !matches!(self.world.tys.kind(box_inner), K::Dyn | K::Slice | K::Str)
        {
            let boxed_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), f_ptr, 0);
            let inner_ref = self.world.tys.reference(box_inner, true);
            return self.emit_io_rewind((V::Scalar(boxed_ptr), inner_ref), ret_ty, expr);
        }
        let orig_inner = f_inner;
        let orig_ptr = f_ptr;
        while self.world.tys.kind(f_inner).is_ref() {
            f_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), f_ptr, 0);
            f_inner = self.world.tys.inner(f_inner);
        }
        if self.world.tys.kind(f_inner) == K::Adt
            && self.world.path_eq(self.world.tys.a(f_inner), "std::fs::File")
            && self.lay(f_inner)?.size == 4
        {
            let fd = self.b.load(Type::I32, MemFlags::aligned(4), f_ptr, 0);
            let lseek_fn = self.ctx.get_or_declare_func(
                self.module,
                "lseek",
                Signature::new(&[Type::I32, Type::I64, Type::I32], &[Type::I64]),
                Linkage::Import,
                Visibility::Default,
            );
            let z64 = self.b.iconst(Type::I64, 0);
            let seek_set = self.b.iconst(Type::I32, 0);
            let rc = self.b.call(lseek_fn, &[fd, z64, seek_set], &[Type::I64])[0];
            let is_err = self.b.icmp(IntCC::Slt, rc, z64);
            let dest = self.dest(ret_ty)?;
            let ok_bb = self.b.create_block();
            let err_bb = self.b.create_block();
            let join_bb = self.b.create_block();
            self.b.brif(is_err, err_bb, &[], ok_bb, &[]);
            self.b.switch_to_block(ok_bb);
            let ov = self.construct(ret_ty, ok_v, &[V::Zst])?;
            if let Some(d) = dest {
                self.store(d, ov, ret_ty)?;
            }
            self.b.jump(join_bb, &[]);
            self.b.switch_to_block(err_bb);
            if let Some(ev) = self.emit_last_os_error(err_ty, expr)? {
                let er = self.construct(ret_ty, err_v, &[ev])?;
                if let Some(d) = dest {
                    self.store(d, er, ret_ty)?;
                }
            }
            self.b.jump(join_bb, &[]);
            self.b.switch_to_block(join_bb);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }
        if self.world.tys.kind(f_inner) == K::Adt
            && self.world.path_eq(self.world.tys.a(f_inner), "core::io::cursor::Cursor")
            && let Some((pos_off, pos_ty)) = self.field_offset_by_name(f_inner, "pos")?
            && self.world.tys.kind(pos_ty) == K::U64
        {
            let zero64 = self.b.iconst(Type::I64, 0);
            self.b.store(MemFlags::aligned(8), zero64, f_ptr, pos_off as i32);
            return self.construct(ret_ty, ok_v, &[V::Zst]).map(Some);
        }
        if let Some((_, pos_off, filled_off, inner_off, inner_ty)) = self.buf_reader_offsets(f_inner)? {
            let zero64 = self.b.iconst(Type::I64, 0);
            self.b.store(MemFlags::aligned(8), zero64, f_ptr, pos_off as i32);
            self.b.store(MemFlags::aligned(8), zero64, f_ptr, filled_off as i32);
            let ip = self.ptr_add(f_ptr, inner_off);
            let iref = self.world.tys.reference(inner_ty, true);
            return self.emit_io_rewind((V::Scalar(ip), iref), ret_ty, expr);
        }
        if self.world.tys.kind(f_inner) == K::Adt
            && self.world.path_small(self.world.tys.a(f_inner)) == "alloc::io::buffered::bufwriter::BufWriter"
            && let Some((buf_off, buf_ty)) = self.field_offset_by_name(f_inner, "buf")?
            && let Some((inner_off, inner_ty)) = self.field_offset_by_name(f_inner, "inner")?
            && let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(buf_ty)?
        {
            let buf_ptr = self.ptr_add(f_ptr, buf_off);
            let data_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), buf_ptr, ptr_off as i32);
            let data_len = self.b.load(Type::I64, MemFlags::aligned(8), buf_ptr, len_off as i32);
            let zero64 = self.b.iconst(Type::I64, 0);
            let has_buf = self.b.icmp(IntCC::Ne, data_len, zero64);
            let ip = self.ptr_add(f_ptr, inner_off);
            let iref = self.world.tys.reference(inner_ty, true);
            let dest = self.dest(ret_ty)?;
            let flush_bb = self.b.create_block();
            let rewind_bb = self.b.create_block();
            let join_bb = self.b.create_block();
            self.b.brif(has_buf, flush_bb, &[], rewind_bb, &[]);
            self.b.switch_to_block(flush_bb);
            if let Some(fres) = self.emit_io_write_all(V::Scalar(ip), iref, inner_ty, data_ptr, data_len, ret_ty, expr)? {
                let fres_p = self.spill(fres, ret_ty)?;
                let ok_flush = self.b.create_block();
                let err_flush = self.b.create_block();
                if let Some(is_ok) = self.variant_test(fres_p, ret_ty, ok_v)? {
                    self.b.brif(is_ok, ok_flush, &[], err_flush, &[]);
                } else {
                    self.b.jump(ok_flush, &[]);
                }
                self.b.switch_to_block(ok_flush);
                self.b.store(MemFlags::aligned(8), zero64, buf_ptr, len_off as i32);
                self.b.jump(rewind_bb, &[]);
                self.b.switch_to_block(err_flush);
                if let Some(d) = dest {
                    let fv = self.read(fres_p, ret_ty)?;
                    self.store(d, fv, ret_ty)?;
                }
                self.b.jump(join_bb, &[]);
            } else {
                self.b.jump(rewind_bb, &[]);
            }
            self.b.switch_to_block(rewind_bb);
            let Some(rval) = self.emit_io_rewind((V::Scalar(ip), iref), ret_ty, expr)? else {
                return Ok(None);
            };
            if let Some(d) = dest {
                self.store(d, rval, ret_ty)?;
            }
            self.b.jump(join_bb, &[]);
            self.b.switch_to_block(join_bb);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }
        let Some(seek_trait) = self
            .world
            .path_def("core::io::seek::Seek")
            .or_else(|| self.world.path_def("std::io::Seek"))
            .or_else(|| self.world.path_def("alloc::io::seek::Seek"))
        else {
            return Ok(None);
        };
        let Some(seek_method) = self.world.trait_method(seek_trait, "seek") else {
            return Ok(None);
        };
        let Some(seek_from_def) = self
            .world
            .path_def("core::io::seek::SeekFrom")
            .or_else(|| self.world.path_def("std::io::SeekFrom"))
            .or_else(|| self.world.path_def("alloc::io::seek::SeekFrom"))
        else {
            return Ok(None);
        };
        let Some(start_v) = self.adt_variant_by_name(seek_from_def, "Start") else {
            return Ok(None);
        };
        let (target_ty, target_ptr, impl_fn, rargs) = if let Some((def, args)) = self.io_trait_impl(seek_method, orig_inner) {
            (orig_inner, orig_ptr, def, args)
        } else if f_inner != orig_inner
            && let Some((def, args)) = self.io_trait_impl(seek_method, f_inner)
        {
            (f_inner, f_ptr, def, args)
        } else {
            return Ok(None);
        };
        let sf_ty = self.world.tys.adt(seek_from_def, &[]);
        let zero64 = self.b.iconst(Type::I64, 0);
        let sf_val = self.construct(sf_ty, start_v, &[V::Scalar(zero64)])?;
        let seek_ret_ty = self.world.tys.adt(res_def, &[Tys::prim(K::U64), err_ty]);
        let target_ref = self.world.tys.reference(target_ty, true);
        let abi = self.abi_for(impl_fn, rargs, expr)?;
        let sres = self.call_args(&abi, &[(V::Scalar(target_ptr), target_ref), (sf_val, sf_ty)], seek_ret_ty)?;
        let sres_p = self.spill(sres, seek_ret_ty)?;
        let dest = self.dest(ret_ty)?;
        let ok_bb = self.b.create_block();
        let err_bb = self.b.create_block();
        let join_bb = self.b.create_block();
        if let Some(is_ok) = self.variant_test(sres_p, seek_ret_ty, ok_v)? {
            self.b.brif(is_ok, ok_bb, &[], err_bb, &[]);
        } else {
            self.b.jump(ok_bb, &[]);
        }
        self.b.switch_to_block(ok_bb);
        let ov = self.construct(ret_ty, ok_v, &[V::Zst])?;
        if let Some(d) = dest {
            self.store(d, ov, ret_ty)?;
        }
        self.b.jump(join_bb, &[]);
        self.b.switch_to_block(err_bb);
        let ep = self.project_field_any(sres_p, seek_ret_ty, err_v, 0, expr)?;
        let ev = self.read(ep, err_ty)?;
        let er = self.construct(ret_ty, err_v, &[ev])?;
        if let Some(d) = dest {
            self.store(d, er, ret_ty)?;
        }
        self.b.jump(join_bb, &[]);
        self.b.switch_to_block(join_bb);
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    fn emit_memory_write(&mut self, recv: (V, Ty), buf: (V, Ty), ret_ty: Ty, vectored: bool, expr: u32) -> R<Option<V>> {
        let writer = self.world.tys.inner(recv.1);
        if self.world.tys.kind(writer) != K::Adt || self.world.tys.arg(ret_ty, 0) != Tys::USIZE {
            return Ok(None);
        }
        let Some(ok) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "Ok") else {
            return Ok(None);
        };
        let adt = self.world.tys.a(writer);
        let (inner_off, inner_ty, position) = if self.world.path_eq(adt, "core::io::cursor::Cursor") {
            let Some((offset, inner)) = self.field_offset_by_name(writer, "inner")? else {
                return Ok(None);
            };
            let Some((pos, pos_ty)) = self.field_offset_by_name(writer, "pos")? else {
                return Ok(None);
            };
            if self.world.tys.kind(pos_ty) != K::U64 {
                return Ok(None);
            }
            (offset, inner, Some(pos))
        } else if self.world.prelude_def("Vec", true) == Some(adt) {
            (0, writer, None)
        } else {
            return Ok(None);
        };
        let bytes = self.world.tys.slice(Tys::U8);
        let target = if self.world.tys.kind(inner_ty) == K::RefMut {
            self.world.tys.inner(inner_ty)
        } else if self.world.tys.kind(inner_ty) == K::Adt && self.world.prelude_def("Box", true) == Some(self.world.tys.a(inner_ty)) {
            self.world.tys.arg(inner_ty, 0)
        } else {
            inner_ty
        };
        let vector = self.vec_field_offsets(target)?;
        let array = self.world.tys.kind(target) == K::Array && self.world.tys.inner(target) == Tys::U8;
        if let Some((_, _, _, elem)) = vector {
            if elem != Tys::U8
                || self.world.prelude_def("Vec", true) != Some(self.world.tys.a(target))
                || !self.uses_global_allocator(target)
            {
                return Ok(None);
            }
        } else if !array && target != bytes {
            return Ok(None);
        }
        let addr = self.scalar(recv.0, recv.1)?;
        let field = self.ptr_add(addr, inner_off);
        let storage = if target == inner_ty {
            field
        } else {
            self.b.load(Type::Ptr, MemFlags::aligned(8), field, 0)
        };
        let (input, count) = self.pair(buf.0, buf.1)?;
        let zero = self.b.iconst(Type::I64, 0);
        let (data, size, loop_state) = if vectored {
            let header = self.b.create_block();
            let body = self.b.create_block();
            let done = self.b.create_block();
            let index = self.b.append_block_param(header, Type::I64);
            let total = self.b.append_block_param(header, Type::I64);
            let written = self.b.append_block_param(done, Type::I64);
            self.b.jump(header, &[zero, zero]);
            self.b.switch_to_block(header);
            let more = self.b.icmp(IntCC::Ult, index, count);
            self.b.brif(more, body, &[], done, &[total]);
            self.b.switch_to_block(body);
            let stride = self.b.iconst(Type::I64, 16);
            let offset = self.b.binary(BinaryOp::Imul, index, stride);
            let off = self.b.cast(CastOp::Bitcast, Type::Ptr, offset);
            let slot = self.b.binary(BinaryOp::Iadd, input, off);
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), slot, 0);
            let size = self.b.load(Type::I64, MemFlags::aligned(8), slot, 8);
            (ptr, size, Some((header, done, index, total, written)))
        } else {
            (input, count, None)
        };
        let pos_off = position.unwrap_or_else(|| vector.unwrap().2);
        let pos = self.b.load(Type::I64, MemFlags::aligned(8), addr, pos_off as i32);
        let (base, start, n) = if let Some((ptr_off, cap_off, len_off, elem)) = vector {
            let len = self.b.load(Type::I64, MemFlags::aligned(8), storage, len_off as i32);
            let end = self.b.binary(BinaryOp::Iadd, pos, size);
            let limit = self.b.iconst(Type::I64, i64::MAX as u128);
            let overflow = self.b.icmp(IntCC::Ult, end, pos);
            let too_large = self.b.icmp(IntCC::Ugt, end, limit);
            let invalid = self.b.binary(BinaryOp::Bor, overflow, too_large);
            self.panic_if(invalid, "panic_const_add_overflow", expr, &[])?;
            let grows = self.b.icmp(IntCC::Ugt, end, len);
            let new_len = self.b.select(grows, end, len);
            let extra = self.b.binary(BinaryOp::Isub, new_len, len);
            if !self.emit_vec_grow(storage, ptr_off, cap_off, len_off, elem, extra)? {
                return Err(Error::Unsupported("byte buffer allocation", expr));
            }
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), storage, ptr_off as i32);
            if position.is_some() {
                let gap = self.b.icmp(IntCC::Ugt, pos, len);
                let diff = self.b.binary(BinaryOp::Isub, pos, len);
                let padding = self.b.select(gap, diff, zero);
                let tail = self.b.cast(CastOp::Bitcast, Type::Ptr, len);
                let from = self.b.binary(BinaryOp::Iadd, ptr, tail);
                let byte = self.b.iconst(Type::I8, 0);
                self.b.memset(from, byte, padding);
                self.b.store(MemFlags::aligned(8), new_len, storage, len_off as i32);
            }
            (ptr, pos, size)
        } else {
            let len = if array {
                self.b.iconst(Type::I64, self.world.tys.b(target) as u128)
            } else {
                self.b.load(Type::I64, MemFlags::aligned(8), field, 8)
            };
            let valid = self.b.icmp(IntCC::Ult, pos, len);
            let start = self.b.select(valid, pos, len);
            let space = self.b.binary(BinaryOp::Isub, len, start);
            let short = self.b.icmp(IntCC::Ult, space, size);
            (storage, start, self.b.select(short, space, size))
        };
        let offset = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
        let dst = self.b.binary(BinaryOp::Iadd, base, offset);
        self.b.memcpy(dst, data, n);
        let end = self.b.binary(BinaryOp::Iadd, pos, n);
        self.b.store(MemFlags::aligned(8), end, addr, pos_off as i32);
        let result = if let Some((header, done, index, total, written)) = loop_state {
            let one = self.b.iconst(Type::I64, 1);
            let next = self.b.binary(BinaryOp::Iadd, index, one);
            let sum = self.b.binary(BinaryOp::Iadd, total, n);
            let full = self.b.icmp(IntCC::Eq, n, size);
            self.b.brif(full, header, &[next, sum], done, &[sum]);
            self.b.switch_to_block(done);
            written
        } else {
            n
        };
        self.construct(ret_ty, ok, &[V::Scalar(result)]).map(Some)
    }

    fn emit_io_write_vectored(&mut self, recv: (V, Ty), bufs: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Result", true) != Some(self.world.tys.a(ret_ty)) {
            return Ok(None);
        }
        let item = self.world.tys.inner(self.world.tys.inner(bufs.1));
        let item_lay = self.lay(item)?;
        if item_lay.size != 16 {
            return Ok(None);
        }
        if self.world.tys.kind(item) == K::Adt
            && self.world.path_eq(self.world.tys.a(item), "core::io::io_slice::IoSlice")
            && let Some(value) = self.emit_memory_write(recv, bufs, ret_ty, true, expr)?
        {
            return Ok(Some(value));
        }
        let io_write_trait = self
            .world
            .path_def("std::io::Write")
            .or_else(|| self.world.path_def("core::io::write::Write"));
        let Some(write_method) = io_write_trait.and_then(|tr| self.world.trait_method(tr, "write")) else {
            return Ok(None);
        };
        let Some(ok_v) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "Ok") else {
            return Ok(None);
        };
        let (ptr, count) = self.pair(bufs.0, bufs.1)?;
        let bytes_sl = self.world.tys.slice(Tys::U8);
        let bytes_ref_ty = self.world.tys.reference(bytes_sl, false);
        let dest = self.dest(ret_ty)?;
        let index = self.b.declare_var(Type::I64);
        let zero = self.b.iconst(Type::I64, 0);
        let one = self.b.iconst(Type::I64, 1);
        self.b.def_var(index, zero);
        let test = self.b.create_block();
        let item_bb = self.b.create_block();
        let next = self.b.create_block();
        let write_bb = self.b.create_block();
        let empty = self.b.create_block();
        let done = self.b.create_block();
        self.b.jump(test, &[]);
        self.b.switch_to_block(test);
        let i = self.b.use_var(index);
        let more = self.b.icmp(IntCC::Ult, i, count);
        self.b.brif(more, item_bb, &[], empty, &[]);
        self.b.switch_to_block(item_bb);
        let stride = self.b.iconst(Type::I64, item_lay.size as u128);
        let offset = self.b.binary(BinaryOp::Imul, stride, i);
        let offset = self.b.cast(CastOp::Bitcast, Type::Ptr, offset);
        let slot = self.b.binary(BinaryOp::Iadd, ptr, offset);
        let size = self.b.load(Type::I64, MemFlags::aligned(8), slot, 8);
        let any = self.b.icmp(IntCC::Ne, size, zero);
        self.b.brif(any, write_bb, &[], next, &[]);
        self.b.switch_to_block(next);
        let inc = self.b.binary(BinaryOp::Iadd, i, one);
        self.b.def_var(index, inc);
        self.b.jump(test, &[]);
        self.b.switch_to_block(write_bb);
        let data = self.b.load(Type::Ptr, MemFlags::aligned(8), slot, 0);
        let call_args = [recv, (V::Pair(data, size), bytes_ref_ty)];
        let w_inner = self.world.tys.inner(recv.1);
        let res = if let Some(v) = self.try_lower_iter_fmt_method(write_method, &call_args, ret_ty, expr)? {
            v
        } else if let Some(v) = self.try_lower_std_method(write_method, &call_args, ret_ty, expr)? {
            v
        } else if let Some((impl_fn, rargs)) = self.io_trait_impl(write_method, w_inner) {
            let abi = self.abi_for(impl_fn, rargs, expr)?;
            self.call_args(&abi, &call_args, ret_ty)?
        } else {
            return Err(Error::Unsupported("vectored writer implementation", expr));
        };
        if let Some(d) = dest {
            self.store(d, res, ret_ty)?;
        }
        self.b.jump(done, &[]);
        self.b.switch_to_block(empty);
        let zres = self.construct(ret_ty, ok_v, &[V::Scalar(zero)])?;
        if let Some(d) = dest {
            self.store(d, zres, ret_ty)?;
        }
        self.b.jump(done, &[]);
        self.b.switch_to_block(done);
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    fn emit_io_write_all_vectored(&mut self, recv: (V, Ty), bufs: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Result", true) != Some(self.world.tys.a(ret_ty)) {
            return Ok(None);
        }
        let item = self.world.tys.inner(self.world.tys.inner(bufs.1));
        let item_lay = self.lay(item)?;
        if item_lay.size != 16 {
            return Ok(None);
        }
        let res_def = self.world.tys.a(ret_ty);
        let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
            return Ok(None);
        };
        let (ptr, count) = self.pair(bufs.0, bufs.1)?;
        let w_inner = self.world.tys.inner(recv.1);
        let dest = self.dest(ret_ty)?;
        let index = self.b.declare_var(Type::I64);
        let zero = self.b.iconst(Type::I64, 0);
        let one = self.b.iconst(Type::I64, 1);
        self.b.def_var(index, zero);
        let hdr = self.b.create_block();
        let body = self.b.create_block();
        let write_bb = self.b.create_block();
        let step_bb = self.b.create_block();
        let err_bb = self.b.create_block();
        let ok_bb = self.b.create_block();
        let done = self.b.create_block();
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(hdr);
        let i = self.b.use_var(index);
        let more = self.b.icmp(IntCC::Ult, i, count);
        self.b.brif(more, body, &[], ok_bb, &[]);
        self.b.switch_to_block(body);
        let stride = self.b.iconst(Type::I64, item_lay.size as u128);
        let offset = self.b.binary(BinaryOp::Imul, stride, i);
        let offset = self.b.cast(CastOp::Bitcast, Type::Ptr, offset);
        let slot = self.b.binary(BinaryOp::Iadd, ptr, offset);
        let size = self.b.load(Type::I64, MemFlags::aligned(8), slot, 8);
        let any = self.b.icmp(IntCC::Ne, size, zero);
        self.b.brif(any, write_bb, &[], step_bb, &[]);
        self.b.switch_to_block(write_bb);
        let data = self.b.load(Type::Ptr, MemFlags::aligned(8), slot, 0);
        let Some(wres) = self.emit_io_write_all(recv.0, recv.1, w_inner, data, size, ret_ty, expr)? else {
            return Ok(None);
        };
        let wp = self.spill(wres, ret_ty)?;
        if let Some(is_ok) = self.variant_test(wp, ret_ty, ok_v)? {
            self.b.brif(is_ok, step_bb, &[], err_bb, &[]);
        } else {
            self.b.jump(step_bb, &[]);
        }
        self.b.switch_to_block(err_bb);
        let err_v = self.read(wp, ret_ty)?;
        if let Some(d) = dest {
            self.store(d, err_v, ret_ty)?;
        }
        self.b.jump(done, &[]);
        self.b.switch_to_block(step_bb);
        let inc = self.b.binary(BinaryOp::Iadd, i, one);
        self.b.def_var(index, inc);
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(ok_bb);
        let ok_res = self.construct(ret_ty, ok_v, &[V::Zst])?;
        if let Some(d) = dest {
            self.store(d, ok_res, ret_ty)?;
        }
        self.b.jump(done, &[]);
        self.b.switch_to_block(done);
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    pub(super) fn try_lower_io_vtable_thunk(
        &mut self,
        trait_def: u32,
        method_def: u32,
        concrete_ty: Ty,
        margs: &[Ty],
        node: u32,
    ) -> R<Option<FuncId>> {
        let tpath = self.world.path_small(trait_def);
        let is_read = matches!(tpath.as_str(), "std::io::Read" | "alloc::io::read::Read");
        let is_write = matches!(tpath.as_str(), "std::io::Write" | "core::io::write::Write");
        if !is_read && !is_write {
            return Ok(None);
        }
        let mname = self.world.name(method_def).to_string();
        let supported = if is_read {
            matches!(
                mname.as_str(),
                "read"
                    | "read_vectored"
                    | "is_read_vectored"
                    | "read_to_end"
                    | "read_to_string"
                    | "read_exact"
                    | "read_buf"
                    | "read_buf_exact"
            )
        } else {
            matches!(
                mname.as_str(),
                "write" | "flush" | "write_vectored" | "is_write_vectored" | "write_all" | "write_all_vectored" | "write_fmt"
            )
        };
        if !supported {
            return Ok(None);
        }
        if let Some((impl_fn, rlist)) = self.world.resolve_trait_call(method_def, &[concrete_ty]) {
            let rargs = self.world.tys.tuple(&rlist);
            if !self.world.ext.def_src.contains_key(&impl_fn)
                || (self.ctx.allow_cold_mono && self.world.def_node[impl_fn as usize] != NONE)
                || self.world.ext_mono(impl_fn, rargs).is_some()
            {
                return Ok(None);
            }
        }
        let m_raw_sig = self.world.ext_def_ty(method_def);
        if m_raw_sig.is_none() || m_raw_sig == Tys::ERROR {
            return Ok(None);
        }
        let m_sub = self.world.subst_ty(m_raw_sig, margs);
        let m_norm = self.world.normalize_deep(m_sub);
        if self.world.tys.has_param(m_norm) {
            return Ok(None);
        }
        let Ok((msig, arg_passes, mret_pass)) = super::fn_abi(self.world, m_norm) else {
            return Ok(None);
        };
        let fn_parts = self.world.tys.args_of(m_norm).to_vec();
        let Some((&m_ret_ty, param_tys)) = fn_parts.split_last() else {
            return Ok(None);
        };
        if arg_passes.len() != param_tys.len() {
            return Ok(None);
        }
        let thunk_name = format!(
            "__front_io_vt_{}_{}_{:016x}",
            if is_read { "r" } else { "w" },
            mname,
            self.stable_ty_hash(concrete_ty)
        );
        let thunk_id = self
            .ctx
            .get_or_declare_func(self.module, &thunk_name, msig.clone(), Linkage::Local, Visibility::Default);
        if self.module.func(thunk_id).body.is_some() {
            return Ok(Some(thunk_id));
        }
        let saved_b = std::mem::replace(&mut self.b, FunctionBuilder::new(&msig));
        let saved_async = self.async_cx.take();
        let saved_chain = std::mem::take(&mut self.chain_cache);
        let saved_scopes = std::mem::take(&mut self.scopes);
        let saved_temps = std::mem::take(&mut self.temps);
        let saved_no_temps = self.no_temps;
        self.no_temps = 1;
        let e = self.b.entry_block();
        let params: Vec<Value> = self.b.block_params(e).to_vec();
        let mut cursor = usize::from(mret_pass == Pass::Indirect);
        let mut unpacked: Vec<(V, Ty)> = Vec::with_capacity(param_tys.len());
        let mut unpack_ok = true;
        for (&pass, &pty) in arg_passes.iter().zip(param_tys.iter()) {
            match pass {
                Pass::Ignore => unpacked.push((V::Zst, pty)),
                Pass::Direct if cursor < params.len() => {
                    unpacked.push((V::Scalar(params[cursor]), pty));
                    cursor += 1;
                }
                Pass::Pair if cursor + 1 < params.len() => {
                    unpacked.push((V::Pair(params[cursor], params[cursor + 1]), pty));
                    cursor += 2;
                }
                Pass::Indirect if cursor < params.len() => {
                    unpacked.push((V::Mem(params[cursor]), pty));
                    cursor += 1;
                }
                _ => {
                    unpack_ok = false;
                    break;
                }
            }
        }
        let built_ok = if unpack_ok {
            let lowered = match self.try_lower_iter_fmt_method(method_def, &unpacked, m_ret_ty, node) {
                Ok(Some(v)) => Some(v),
                Ok(None) => self.try_lower_std_method(method_def, &unpacked, m_ret_ty, node).unwrap_or_default(),
                Err(_) => None,
            };
            if let Some(rv) = lowered {
                match mret_pass {
                    Pass::Ignore => {
                        self.b.ret(&[]);
                        true
                    }
                    Pass::Indirect => {
                        if !params.is_empty() && self.store(Place::Mem(params[0], None), rv, m_ret_ty).is_ok() {
                            self.b.ret(&[]);
                            true
                        } else {
                            false
                        }
                    }
                    Pass::Direct => {
                        if let Ok(sc) = self.scalar(rv, m_ret_ty) {
                            self.b.ret(&[sc]);
                            true
                        } else {
                            false
                        }
                    }
                    Pass::Pair => {
                        if let Ok((a, b)) = self.pair(rv, m_ret_ty) {
                            self.b.ret(&[a, b]);
                            true
                        } else {
                            false
                        }
                    }
                    _ => false,
                }
            } else {
                false
            }
        } else {
            false
        };
        self.chain_cache = saved_chain;
        self.scopes = saved_scopes;
        self.temps = saved_temps;
        self.no_temps = saved_no_temps;
        self.async_cx = saved_async;
        let finished = std::mem::replace(&mut self.b, saved_b).finish();
        if built_ok {
            if self.module.funcs[thunk_id].linkage == Linkage::Import {
                self.module.funcs[thunk_id].linkage = Linkage::Local;
            }
            self.module.funcs[thunk_id].body = Some(finished);
            Ok(Some(thunk_id))
        } else {
            Ok(None)
        }
    }

    fn io_trait_impl(&mut self, method: u32, inner: Ty) -> Option<(u32, Ty)> {
        let (def, args) = self.world.resolve_trait_call(method, &[inner])?;
        let args = self.world.tys.tuple(&args);
        if !self.world.ext.def_src.contains_key(&def)
            || (self.ctx.allow_cold_mono && self.world.def_node[def as usize] != NONE)
            || self.world.ext_mono(def, args).is_some()
        {
            return Some((def, args));
        }
        None
    }

    fn emit_reader_vectored(&mut self, recv: (V, Ty), bufs: (V, Ty), ret_ty: Ty, expr: u32) -> R<V> {
        let item = self.world.tys.inner(self.world.tys.inner(bufs.1));
        let layout = self.lay(item)?;
        let (outer, repr) = self
            .field_offset_by_name(item, "0")?
            .ok_or(Error::Unsupported("IoSliceMut", expr))?;
        let (vec, iovec) = self
            .field_offset_by_name(repr, "vec")?
            .ok_or(Error::Unsupported("IoSliceMut repr", expr))?;
        let (base, _) = self
            .field_offset_by_name(iovec, "iov_base")?
            .ok_or(Error::Unsupported("iov_base", expr))?;
        let (len, _) = self
            .field_offset_by_name(iovec, "iov_len")?
            .ok_or(Error::Unsupported("iov_len", expr))?;
        let (ptr, count) = self.pair(bufs.0, bufs.1)?;
        let index = self.b.declare_var(Type::I64);
        let zero = self.b.iconst(Type::I64, 0);
        self.b.def_var(index, zero);
        let test = self.b.create_block();
        let item_bb = self.b.create_block();
        let next = self.b.create_block();
        let read = self.b.create_block();
        let empty = self.b.create_block();
        let done = self.b.create_block();
        let dest = self.dest(ret_ty)?.ok_or(Error::Unsupported("vectored result", expr))?;
        self.b.jump(test, &[]);
        self.b.switch_to_block(test);
        let i = self.b.use_var(index);
        let more = self.b.icmp(IntCC::Ult, i, count);
        self.b.brif(more, item_bb, &[], empty, &[]);
        self.b.switch_to_block(item_bb);
        let stride = self.b.iconst(Type::I64, layout.size as u128);
        let offset = self.b.binary(BinaryOp::Imul, stride, i);
        let offset = self.b.cast(CastOp::Bitcast, Type::Ptr, offset);
        let slot = self.b.binary(BinaryOp::Iadd, ptr, offset);
        let size = self.b.load(Type::I64, MemFlags::aligned(8), slot, (outer + vec + len) as i32);
        let any = self.b.icmp(IntCC::Ne, size, zero);
        self.b.brif(any, read, &[], next, &[]);
        self.b.switch_to_block(next);
        let one = self.b.iconst(Type::I64, 1);
        let inc = self.b.binary(BinaryOp::Iadd, i, one);
        self.b.def_var(index, inc);
        self.b.jump(test, &[]);
        self.b.switch_to_block(read);
        let data = self.b.load(Type::Ptr, MemFlags::aligned(8), slot, (outer + vec + base) as i32);
        let result = self
            .emit_io_read_chunk(recv.0, recv.1, data, size, ret_ty, expr)?
            .ok_or(Error::Unsupported("vectored read", expr))?;
        self.store(dest, result, ret_ty)?;
        self.b.jump(done, &[]);
        self.b.switch_to_block(empty);
        let ok = self
            .adt_variant_by_name(self.world.tys.a(ret_ty), "Ok")
            .ok_or(Error::Unsupported("vectored result", expr))?;
        let result = self.construct(ret_ty, ok, &[V::Scalar(zero)])?;
        self.store(dest, result, ret_ty)?;
        self.b.jump(done, &[]);
        self.b.switch_to_block(done);
        self.read(dest, ret_ty)
    }

    fn emit_reader_cursor(&mut self, recv: (V, Ty), cursor: (V, Ty), exact: bool, ret_ty: Ty, expr: u32) -> R<V> {
        let (data_off, _) = self
            .field_offset_by_name(cursor.1, "buf")?
            .ok_or(Error::Unsupported("cursor buffer", expr))?;
        let (owner_off, owner) = self
            .field_offset_by_name(cursor.1, "borrowed_buf")?
            .ok_or(Error::Unsupported("cursor owner", expr))?;
        let owner_ty = self.world.tys.arg(owner, 0);
        let (buf_off, _) = self
            .field_offset_by_name(owner_ty, "buf")?
            .ok_or(Error::Unsupported("borrowed buffer", expr))?;
        let (filled_off, _) = self
            .field_offset_by_name(owner_ty, "filled")?
            .ok_or(Error::Unsupported("borrowed length", expr))?;
        let p = self.spill(cursor.0, cursor.1)?;
        let addr = self.place_addr(p, cursor.1, expr)?;
        let data = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, data_off as i32);
        let buf = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, owner_off as i32);
        let cap = self.b.load(Type::I64, MemFlags::aligned(8), buf, (buf_off + 8) as i32);
        let res = self.world.tys.a(ret_ty);
        let err_ty = self.world.tys.arg(ret_ty, 1);
        let read_ty = self.world.tys.adt(res, &[Tys::USIZE, err_ty]);
        let ok = self
            .adt_variant_by_name(res, "Ok")
            .ok_or(Error::Unsupported("cursor result", expr))?;
        let err = self
            .adt_variant_by_name(res, "Err")
            .ok_or(Error::Unsupported("cursor error", expr))?;
        let dest = self.dest(ret_ty)?.ok_or(Error::Unsupported("cursor result", expr))?;
        let test = self.b.create_block();
        let read = self.b.create_block();
        let success = self.b.create_block();
        let failed = self.b.create_block();
        let complete = self.b.create_block();
        let done = self.b.create_block();
        self.b.jump(test, &[]);
        self.b.switch_to_block(test);
        let filled = self.b.load(Type::I64, MemFlags::aligned(8), buf, filled_off as i32);
        let space = self.b.icmp(IntCC::Ult, filled, cap);
        self.b.brif(space, read, &[], complete, &[]);
        self.b.switch_to_block(read);
        let left = self.b.binary(BinaryOp::Isub, cap, filled);
        let offset = self.b.cast(CastOp::Bitcast, Type::Ptr, filled);
        let dst = self.b.binary(BinaryOp::Iadd, data, offset);
        let result = self
            .emit_io_read_chunk(recv.0, recv.1, dst, left, read_ty, expr)?
            .ok_or(Error::Unsupported("cursor read", expr))?;
        let rp = self.spill(result, read_ty)?;
        let is_ok = self
            .variant_test(rp, read_ty, ok)?
            .ok_or(Error::Unsupported("cursor read tag", expr))?;
        self.b.brif(is_ok, success, &[], failed, &[]);
        self.b.switch_to_block(failed);
        let ep = self.project_field_any(rp, read_ty, err, 0, expr)?;
        if exact {
            let error = self.place_addr(ep, err_ty, expr)?;
            let interrupted = self.io_error_interrupted(error, err_ty, expr)?;
            let retry = self.b.create_block();
            let propagate = self.b.create_block();
            self.b.brif(interrupted, retry, &[], propagate, &[]);
            self.b.switch_to_block(retry);
            let pad = self.cleanup_pad()?;
            self.drop_glue(error, err_ty, pad)?;
            self.b.jump(test, &[]);
            self.b.switch_to_block(propagate);
        }
        let error = self.read(ep, err_ty)?;
        let result = self.construct(ret_ty, err, &[error])?;
        self.store(dest, result, ret_ty)?;
        self.b.jump(done, &[]);
        self.b.switch_to_block(success);
        let np = self.project_field_any(rp, read_ty, ok, 0, expr)?;
        let count = self.read(np, Tys::USIZE)?;
        let n = self.scalar(count, Tys::USIZE)?;
        let next = self.b.binary(BinaryOp::Iadd, filled, n);
        self.b.store(MemFlags::aligned(8), next, buf, filled_off as i32);
        if exact {
            let eof = self.b.create_block();
            let progress = self.b.icmp(IntCC::Ne, next, filled);
            self.b.brif(progress, test, &[], eof, &[]);
            self.b.switch_to_block(eof);
            let error = self.simple_io_error("UnexpectedEof", expr)?;
            let result = self.construct(ret_ty, err, &[error])?;
            self.store(dest, result, ret_ty)?;
            self.b.jump(done, &[]);
        } else {
            self.b.jump(complete, &[]);
        }
        self.b.switch_to_block(complete);
        let result = self.construct(ret_ty, ok, &[V::Zst])?;
        self.store(dest, result, ret_ty)?;
        self.b.jump(done, &[]);
        self.b.switch_to_block(done);
        self.read(dest, ret_ty)
    }

    fn emit_buf_reader(&mut self, recv: (V, Ty), output: Option<(Value, Value)>, ret_ty: Ty, expr: u32) -> R<V> {
        let (box_off, pos_off, filled_off, inner_off, inner_ty) = self
            .buf_reader_offsets(self.world.tys.inner(recv.1))?
            .ok_or(Error::Unsupported("buffered reader layout", expr))?;
        let res_def = self.world.tys.a(ret_ty);
        let ok_v = self
            .adt_variant_by_name(res_def, "Ok")
            .ok_or(Error::Unsupported("read result", expr))?;
        let err_v = self
            .adt_variant_by_name(res_def, "Err")
            .ok_or(Error::Unsupported("read error", expr))?;
        let err_ty = self.world.tys.arg(ret_ty, 1);
        let read_ty = self.world.tys.adt(res_def, &[Tys::USIZE, err_ty]);
        let addr = self.scalar(recv.0, recv.1)?;
        let data = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, box_off as i32);
        let cap = self.b.load(Type::I64, MemFlags::aligned(8), addr, (box_off + 8) as i32);
        let pos = self.b.load(Type::I64, MemFlags::aligned(8), addr, pos_off as i32);
        let filled = self.b.load(Type::I64, MemFlags::aligned(8), addr, filled_off as i32);
        let zero = self.b.iconst(Type::I64, 0);
        let dest = self.dest(ret_ty)?.ok_or(Error::Unsupported("buffered result", expr))?;
        let refill = self.b.create_block();
        let ready = self.b.create_block();
        let success = self.b.create_block();
        let error = self.b.create_block();
        let done = self.b.create_block();
        let has_data = self.b.icmp(IntCC::Ult, pos, filled);
        self.b.brif(has_data, ready, &[], refill, &[]);

        self.b.switch_to_block(refill);
        let ip = self.ptr_add(addr, inner_off);
        let (inner, ty) = if self.world.tys.kind(inner_ty) == K::RefMut {
            (self.read(Place::Mem(ip, None), inner_ty)?, inner_ty)
        } else {
            (V::Scalar(ip), self.world.tys.reference(inner_ty, true))
        };
        let (ptr, len, bypass) = if let Some((ptr, len)) = output {
            let direct = self.b.icmp(IntCC::Uge, len, cap);
            (self.b.select(direct, ptr, data), self.b.select(direct, len, cap), Some(direct))
        } else {
            (data, cap, None)
        };
        let read = self
            .emit_io_read_chunk(inner, ty, ptr, len, read_ty, expr)?
            .ok_or(Error::Unsupported("buffered read implementation", expr))?;
        let rp = self.spill(read, read_ty)?;
        let is_ok = self.variant_test(rp, read_ty, ok_v)?.ok_or(Error::Unsupported("read tag", expr))?;
        self.b.brif(is_ok, success, &[], error, &[]);

        self.b.switch_to_block(error);
        let place = self.project_field_any(rp, read_ty, err_v, 0, expr)?;
        let err = self.read(place, err_ty)?;
        let failed = self.construct(ret_ty, err_v, &[err])?;
        self.store(dest, failed, ret_ty)?;
        self.b.jump(done, &[]);

        self.b.switch_to_block(success);
        let place = self.project_field_any(rp, read_ty, ok_v, 0, expr)?;
        let count = self.read(place, Tys::USIZE)?;
        let n = self.scalar(count, Tys::USIZE)?;
        let valid = self.b.icmp(IntCC::Ule, n, len);
        let checked = self.b.create_block();
        let invalid = self.b.create_block();
        self.b.brif(valid, checked, &[], invalid, &[]);
        self.b.switch_to_block(invalid);
        self.b.set_cold(invalid);
        self.emit_panic_msg(None, "reader returned more bytes than requested", expr)?;
        self.b.switch_to_block(checked);
        if let Some(direct) = bypass {
            let finish = self.b.create_block();
            let buffered = self.b.create_block();
            self.b.brif(direct, finish, &[], buffered, &[]);
            self.b.switch_to_block(finish);
            let result = self.construct(ret_ty, ok_v, &[V::Scalar(n)])?;
            self.store(dest, result, ret_ty)?;
            self.b.jump(done, &[]);
            self.b.switch_to_block(buffered);
        }
        self.b.store(MemFlags::aligned(8), zero, addr, pos_off as i32);
        self.b.store(MemFlags::aligned(8), n, addr, filled_off as i32);
        self.b.jump(ready, &[]);

        self.b.switch_to_block(ready);
        let start = self.b.load(Type::I64, MemFlags::aligned(8), addr, pos_off as i32);
        let end = self.b.load(Type::I64, MemFlags::aligned(8), addr, filled_off as i32);
        let offset = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
        let src = self.b.binary(BinaryOp::Iadd, data, offset);
        let available = self.b.binary(BinaryOp::Isub, end, start);
        let value = if let Some((dst, len)) = output {
            let smaller = self.b.icmp(IntCC::Ult, available, len);
            let take = self.b.select(smaller, available, len);
            let copy = self.b.create_block();
            let copied = self.b.create_block();
            let nonempty = self.b.icmp(IntCC::Ne, take, zero);
            self.b.brif(nonempty, copy, &[], copied, &[]);
            self.b.switch_to_block(copy);
            self.b.memcpy(dst, src, take);
            self.b.jump(copied, &[]);
            self.b.switch_to_block(copied);
            let next = self.b.binary(BinaryOp::Iadd, start, take);
            self.b.store(MemFlags::aligned(8), next, addr, pos_off as i32);
            V::Scalar(take)
        } else if self.world.tys.arg(ret_ty, 0) == Tys::BOOL {
            V::Scalar(self.b.icmp(IntCC::Ne, available, zero))
        } else {
            V::Pair(src, available)
        };
        let result = self.construct(ret_ty, ok_v, &[value])?;
        self.store(dest, result, ret_ty)?;
        self.b.jump(done, &[]);
        self.b.switch_to_block(done);
        self.read(dest, ret_ty)
    }

    fn emit_io_read_chunk(&mut self, r_val: V, r_ty: Ty, buf_ptr: Value, buf_len: Value, read_ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let r_inner = self.world.tys.inner(r_ty);
        let bytes_sl = self.world.tys.slice(Tys::U8);
        let bytes_mut_ref = self.world.tys.reference(bytes_sl, true);
        if self.world.tys.kind(r_inner) == K::RefMut {
            let slot = self.scalar(r_val, r_ty)?;
            let inner_v = self.read(Place::Mem(slot, None), r_inner)?;
            return self.emit_io_read_chunk(inner_v, r_inner, buf_ptr, buf_len, read_ret_ty, expr);
        }
        if self.world.tys.kind(r_inner) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(r_inner)).as_str(),
                "core::io::util::Chain" | "alloc::io::read::Chain" | "std::io::util::Chain"
            )
            && let Some((f_off, f_ty)) = self.field_offset_by_name(r_inner, "first")?
            && let Some((s_off, s_ty)) = self.field_offset_by_name(r_inner, "second")?
            && let Some((d_off, _)) = self.field_offset_by_name(r_inner, "done_first")?
            && let res_def = self.world.tys.a(read_ret_ty)
            && let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok")
        {
            let addr = self.scalar(r_val, r_ty)?;
            let done_first = self.b.load(Type::I8, MemFlags::aligned(1), addr, d_off as i32);
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            let zero64 = self.b.iconst(Type::I64, 0);
            let dest = self.dest(read_ret_ty)?;
            let first_bb = self.b.create_block();
            let check_zero_bb = self.b.create_block();
            let store_first_bb = self.b.create_block();
            let second_bb = self.b.create_block();
            let join_bb = self.b.create_block();
            let is_done = self.b.icmp(IntCC::Ne, done_first, zero8);
            self.b.brif(is_done, second_bb, &[], first_bb, &[]);
            self.b.switch_to_block(first_bb);
            let fp = self.ptr_add(addr, f_off);
            let (f_val, f_ref) = if self.world.tys.kind(f_ty) == K::RefMut {
                (self.read(Place::Mem(fp, None), f_ty)?, f_ty)
            } else {
                (V::Scalar(fp), self.world.tys.reference(f_ty, true))
            };
            let Some(f_res) = self.emit_io_read_chunk(f_val, f_ref, buf_ptr, buf_len, read_ret_ty, expr)? else {
                return Ok(None);
            };
            let f_rp = self.spill(f_res, read_ret_ty)?;
            let f_is_ok = self
                .variant_test(f_rp, read_ret_ty, ok_v)?
                .unwrap_or_else(|| self.b.iconst(Type::I8, 0));
            self.b.brif(f_is_ok, check_zero_bb, &[], store_first_bb, &[]);
            self.b.switch_to_block(check_zero_bb);
            let np = self.project_field_any(f_rp, read_ret_ty, ok_v, 0, expr)?;
            let nv = self.read(np, Tys::USIZE)?;
            let n = self.scalar(nv, Tys::USIZE)?;
            let n_zero = self.b.icmp(IntCC::Eq, n, zero64);
            let buf_nz = self.b.icmp(IntCC::Ne, buf_len, zero64);
            let switch_second = self.b.binary(BinaryOp::Band, n_zero, buf_nz);
            let mark_done_bb = self.b.create_block();
            self.b.brif(switch_second, mark_done_bb, &[], store_first_bb, &[]);
            self.b.switch_to_block(mark_done_bb);
            self.b.store(MemFlags::aligned(1), one8, addr, d_off as i32);
            self.b.jump(second_bb, &[]);
            self.b.switch_to_block(store_first_bb);
            if let Some(d) = dest {
                let rv = self.read(f_rp, read_ret_ty)?;
                self.store(d, rv, read_ret_ty)?;
            }
            self.b.jump(join_bb, &[]);
            self.b.switch_to_block(second_bb);
            let sp = self.ptr_add(addr, s_off);
            let (s_val, s_ref) = if self.world.tys.kind(s_ty) == K::RefMut {
                (self.read(Place::Mem(sp, None), s_ty)?, s_ty)
            } else {
                (V::Scalar(sp), self.world.tys.reference(s_ty, true))
            };
            let Some(s_res) = self.emit_io_read_chunk(s_val, s_ref, buf_ptr, buf_len, read_ret_ty, expr)? else {
                return Ok(None);
            };
            if let Some(d) = dest {
                self.store(d, s_res, read_ret_ty)?;
            }
            self.b.jump(join_bb, &[]);
            self.b.switch_to_block(join_bb);
            return match dest {
                Some(d) => self.read(d, read_ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }
        if self.world.tys.kind(r_inner) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(r_inner)).as_str(),
                "core::io::util::Take" | "alloc::io::read::Take"
            )
            && let Some((inner_off, inner_ty)) = self.field_offset_by_name(r_inner, "inner")?
            && let Some((lim_off, _)) = self.field_offset_by_name(r_inner, "limit")?
        {
            let take_addr = self.scalar(r_val, r_ty)?;
            let lim = self.b.load(Type::I64, MemFlags::aligned(8), take_addr, lim_off as i32);
            let zero = self.b.iconst(Type::I64, 0);
            let is_zero = self.b.icmp(IntCC::Eq, lim, zero);
            let res_def = self.world.tys.a(read_ret_ty);
            let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
                return Ok(None);
            };
            let dest = self.dest(read_ret_ty)?;
            let zero_bb = self.b.create_block();
            let read_bb = self.b.create_block();
            let done_bb = self.b.create_block();
            self.b.brif(is_zero, zero_bb, &[], read_bb, &[]);
            self.b.switch_to_block(zero_bb);
            let ok0 = self.construct(read_ret_ty, ok_v, &[V::Scalar(zero)])?;
            if let Some(d) = dest {
                self.store(d, ok0, read_ret_ty)?;
            }
            self.b.jump(done_bb, &[]);
            self.b.switch_to_block(read_bb);
            let lt = self.b.icmp(IntCC::Ult, lim, buf_len);
            let cap_len = self.b.select(lt, lim, buf_len);
            let ip = self.ptr_add(take_addr, inner_off);
            let (sub_val, sub_ty) = if self.world.tys.kind(inner_ty) == K::RefMut {
                (self.read(Place::Mem(ip, None), inner_ty)?, inner_ty)
            } else {
                (V::Scalar(ip), self.world.tys.reference(inner_ty, true))
            };
            let Some(res) = self.emit_io_read_chunk(sub_val, sub_ty, buf_ptr, cap_len, read_ret_ty, expr)? else {
                return Ok(None);
            };
            let rp = self.spill(res, read_ret_ty)?;
            let is_ok = self
                .variant_test(rp, read_ret_ty, ok_v)?
                .unwrap_or_else(|| self.b.iconst(Type::I8, 0));
            let upd_bb = self.b.create_block();
            let store_bb = self.b.create_block();
            self.b.brif(is_ok, upd_bb, &[], store_bb, &[]);
            self.b.switch_to_block(upd_bb);
            let np = self.project_field_any(rp, read_ret_ty, ok_v, 0, expr)?;
            let nv = self.read(np, Tys::USIZE)?;
            let n = self.scalar(nv, Tys::USIZE)?;
            let new_lim = self.b.binary(BinaryOp::Isub, lim, n);
            self.b.store(MemFlags::aligned(8), new_lim, take_addr, lim_off as i32);
            self.b.jump(store_bb, &[]);
            self.b.switch_to_block(store_bb);
            if let Some(d) = dest {
                let rv = self.read(rp, read_ret_ty)?;
                self.store(d, rv, read_ret_ty)?;
            }
            self.b.jump(done_bb, &[]);
            self.b.switch_to_block(done_bb);
            return match dest {
                Some(d) => self.read(d, read_ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }
        if self.buf_reader_offsets(r_inner)?.is_some() {
            return self
                .emit_buf_reader((r_val, r_ty), Some((buf_ptr, buf_len)), read_ret_ty, expr)
                .map(Some);
        }
        let io_read_trait = self
            .world
            .path_def("std::io::Read")
            .or_else(|| self.world.path_def("alloc::io::read::Read"));
        let Some(io_read_trait) = io_read_trait else {
            return Ok(None);
        };
        let Some(read_method) = self.world.trait_method(io_read_trait, "read") else {
            return Ok(None);
        };
        if self.world.tys.kind(r_inner) == K::Dyn {
            let dyn_vals = [(r_val, r_ty), (V::Pair(buf_ptr, buf_len), bytes_mut_ref)];
            return self
                .lower_dyn_method_call(read_method, Tys::UNIT, &dyn_vals, read_ret_ty, expr)
                .map(Some);
        }
        if self.world.tys.kind(r_inner) == K::Adt
            && self.world.prelude_def("Box", true) == Some(self.world.tys.a(r_inner))
            && let Some(&box_inner) = self.world.tys.args_of(r_inner).first()
            && self.world.tys.kind(box_inner) == K::Dyn
        {
            let box_ptr = self.scalar(r_val, r_ty)?;
            let dyn_ref_ty = self.world.tys.reference(box_inner, true);
            let fat = self.read(Place::Mem(box_ptr, None), dyn_ref_ty)?;
            let dyn_vals = [(fat, dyn_ref_ty), (V::Pair(buf_ptr, buf_len), bytes_mut_ref)];
            return self
                .lower_dyn_method_call(read_method, Tys::UNIT, &dyn_vals, read_ret_ty, expr)
                .map(Some);
        }
        if let Some(v) = self.try_lower_std_method(
            read_method,
            &[(r_val, r_ty), (V::Pair(buf_ptr, buf_len), bytes_mut_ref)],
            read_ret_ty,
            expr,
        )? {
            return Ok(Some(v));
        }
        let Some((impl_fn, rargs)) = self.io_trait_impl(read_method, r_inner) else {
            return Ok(None);
        };
        let read_abi = self.abi_for(impl_fn, rargs, expr)?;
        self.call_args(&read_abi, &[(r_val, r_ty), (V::Pair(buf_ptr, buf_len), bytes_mut_ref)], read_ret_ty)
            .map(Some)
    }

    pub(super) fn emit_io_read_exact(
        &mut self,
        recv: (V, Ty),
        buf_arg: (V, Ty),
        positional: Option<(u32, Value)>,
        ret_ty: Ty,
        expr: u32,
    ) -> R<Option<V>> {
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Result", true) != Some(self.world.tys.a(ret_ty)) {
            return Ok(None);
        }
        let res_def = self.world.tys.a(ret_ty);
        if self.world.tys.args_of(ret_ty).len() != 2 || self.world.tys.arg(ret_ty, 0) != Tys::UNIT {
            return Ok(None);
        }
        let err_ty = self.world.tys.arg(ret_ty, 1);
        let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
            return Ok(None);
        };
        let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
            return Ok(None);
        };
        if positional.is_none() && !self.can_emit_io_read_chunk(recv.1)? {
            return Ok(None);
        }
        let read_ret_ty = self.world.tys.adt(res_def, &[Tys::USIZE, err_ty]);
        let (buf_ptr, buf_len) = self.pair(buf_arg.0, buf_arg.1)?;
        let pos_var = self.b.declare_var(Type::I64);
        let zero = self.b.iconst(Type::I64, 0);
        self.b.def_var(pos_var, zero);
        let dest = self.dest(ret_ty)?;
        let hdr = self.b.create_block();
        let body = self.b.create_block();
        let ok_bb = self.b.create_block();
        let eof_bb = self.b.create_block();
        let err_bb = self.b.create_block();
        let done_ok = self.b.create_block();
        let exit = self.b.create_block();
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(hdr);
        let pos = self.b.use_var(pos_var);
        let more = self.b.icmp(IntCC::Ult, pos, buf_len);
        self.b.brif(more, body, &[], done_ok, &[]);
        self.b.switch_to_block(body);
        let pos_p = self.b.cast(CastOp::Bitcast, Type::Ptr, pos);
        let cur_ptr = self.b.binary(BinaryOp::Iadd, buf_ptr, pos_p);
        let rem = self.b.binary(BinaryOp::Isub, buf_len, pos);
        let chunk = if let Some((read_at, offset)) = positional {
            let at = self.b.binary(BinaryOp::Iadd, offset, pos);
            let args = [recv, (V::Pair(cur_ptr, rem), buf_arg.1), (V::Scalar(at), Ty(K::U64 as u32))];
            self.call_std_non_generic_fn(read_at, &args, read_ret_ty, expr)?
        } else {
            self.emit_io_read_chunk(recv.0, recv.1, cur_ptr, rem, read_ret_ty, expr)?
        };
        let Some(res) = chunk else {
            return crate::unsupported("exact read implementation", expr);
        };
        let rp = self.spill(res, read_ret_ty)?;
        let is_ok = self
            .variant_test(rp, read_ret_ty, ok_v)?
            .ok_or(Error::Unsupported("exact read result tag", expr))?;
        self.b.brif(is_ok, ok_bb, &[], err_bb, &[]);
        self.b.switch_to_block(ok_bb);
        let np = self.project_field_any(rp, read_ret_ty, ok_v, 0, expr)?;
        let nv = self.read(np, Tys::USIZE)?;
        let n = self.scalar(nv, Tys::USIZE)?;
        let got_zero = self.b.icmp(IntCC::Eq, n, zero);
        let adv_bb = self.b.create_block();
        self.b.brif(got_zero, eof_bb, &[], adv_bb, &[]);
        self.b.switch_to_block(adv_bb);
        let next_pos = self.b.binary(BinaryOp::Iadd, pos, n);
        self.b.def_var(pos_var, next_pos);
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(eof_bb);
        let eof = self.simple_io_error("UnexpectedEof", expr)?;
        let eof_err = self.construct(ret_ty, err_v, &[eof])?;
        if let Some(d) = dest {
            self.store(d, eof_err, ret_ty)?;
        }
        self.b.jump(exit, &[]);
        self.b.switch_to_block(err_bb);
        let ep = self.project_field_any(rp, read_ret_ty, err_v, 0, expr)?;
        let error = self.place_addr(ep, err_ty, expr)?;
        let interrupted = self.io_error_interrupted(error, err_ty, expr)?;
        let retry = self.b.create_block();
        let propagate = self.b.create_block();
        self.b.brif(interrupted, retry, &[], propagate, &[]);
        self.b.switch_to_block(retry);
        let pad = self.cleanup_pad()?;
        self.drop_glue(error, err_ty, pad)?;
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(propagate);
        let ev = self.read(ep, err_ty)?;
        let wrapped_err = self.construct(ret_ty, err_v, &[ev])?;
        if let Some(d) = dest {
            self.store(d, wrapped_err, ret_ty)?;
        }
        self.b.jump(exit, &[]);
        self.b.switch_to_block(done_ok);
        let ok_unit = self.construct(ret_ty, ok_v, &[V::Zst])?;
        if let Some(d) = dest {
            self.store(d, ok_unit, ret_ty)?;
        }
        self.b.jump(exit, &[]);
        self.b.switch_to_block(exit);
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    #[inline(never)]
    fn read_owned_string(&mut self, (value, ty): (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let borrow = self.world.tys.reference(ty, true);
        if !self.can_emit_io_read_chunk(borrow)? {
            return Ok(None);
        }
        let result = self.world.tys.a(ret_ty);
        let string_ty = self.world.tys.arg(ret_ty, 0);
        let error_ty = self.world.tys.arg(ret_ty, 1);
        let read_ty = self.world.tys.adt(result, &[Tys::USIZE, error_ty]);
        let ok = self
            .adt_variant_by_name(result, "Ok")
            .ok_or(Error::Unsupported("read result", expr))?;
        let err = self
            .adt_variant_by_name(result, "Err")
            .ok_or(Error::Unsupported("read error", expr))?;
        let Some(empty) = self.lower_default_of_ty(string_ty, expr)? else {
            return Ok(None);
        };
        let text = self.spill(empty, string_ty)?;
        let addr = self.place_addr(text, string_ty, expr)?;
        let text_ref = self.world.tys.reference(string_ty, true);
        let input = self.spill(value, ty)?;
        let ptr = self.place_addr(input, ty, expr)?;
        let depth = self.temps.len();
        self.temps.push(super::Owned::Temp { addr, ty: string_ty });
        let drop_reader = self.needs_drop(ty)?;
        if drop_reader {
            self.temps.push(super::Owned::Temp { addr: ptr, ty });
        }
        let read = self
            .emit_io_read_text((V::Scalar(ptr), borrow), (V::Scalar(addr), text_ref), false, read_ty, expr)?
            .ok_or(Error::Unsupported("read text", expr))?;
        let outcome = self.spill(read, read_ty)?;
        if drop_reader {
            self.temps.pop();
            let pad = self.cleanup_pad()?;
            self.drop_glue(ptr, ty, pad)?;
        }
        self.temps.truncate(depth);
        let success = self
            .variant_test(outcome, read_ty, ok)?
            .ok_or(Error::Unsupported("read result tag", expr))?;
        let output = self.dest(ret_ty)?.ok_or(Error::Unsupported("read destination", expr))?;
        let yes = self.b.create_block();
        let no = self.b.create_block();
        let done = self.b.create_block();
        self.b.brif(success, yes, &[], no, &[]);
        self.b.switch_to_block(yes);
        let content = self.read(text, string_ty)?;
        let value = self.construct(ret_ty, ok, &[content])?;
        self.store(output, value, ret_ty)?;
        self.b.jump(done, &[]);
        self.b.switch_to_block(no);
        let pad = self.cleanup_pad()?;
        self.drop_glue(addr, string_ty, pad)?;
        let field = self.project_field_any(outcome, read_ty, err, 0, expr)?;
        let error = self.read(field, error_ty)?;
        let value = self.construct(ret_ty, err, &[error])?;
        self.store(output, value, ret_ty)?;
        self.b.jump(done, &[]);
        self.b.switch_to_block(done);
        self.read(output, ret_ty).map(Some)
    }

    fn emit_io_read_text(&mut self, recv: (V, Ty), text: (V, Ty), line: bool, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let ty = self.world.tys.inner(text.1);
        let Some((ptr_off, _, len_off, Tys::U8)) = self.vec_field_offsets(ty)? else {
            return Ok(None);
        };
        let addr = self.scalar(text.0, text.1)?;
        let start = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
        let result = if line {
            let nl = self.b.iconst(Type::I8, b'\n' as u128);
            self.emit_io_read_until(recv, nl, text, ret_ty, expr)?
        } else {
            self.emit_io_read_to_string(recv, text, ret_ty, expr)?
        };
        let Some(result) = result else {
            return Ok(None);
        };
        let from_utf8 = self
            .world
            .path_def("core::str::from_utf8")
            .or_else(|| self.world.path_def("core::str::converts::from_utf8"))
            .ok_or(Error::Unsupported("UTF-8 validator", expr))?;
        let utf8_error = self
            .world
            .path_def("core::str::Utf8Error")
            .or_else(|| self.world.path_def("core::str::error::Utf8Error"))
            .ok_or(Error::Unsupported("UTF-8 error", expr))?;
        let res = self.world.tys.a(ret_ty);
        let ok = self
            .adt_variant_by_name(res, "Ok")
            .ok_or(Error::Unsupported("text read result", expr))?;
        let err = self
            .adt_variant_by_name(res, "Err")
            .ok_or(Error::Unsupported("text read error", expr))?;
        let slice = self.world.tys.slice(Tys::U8);
        let bytes = self.world.tys.reference(slice, false);
        let string = self.world.tys.reference(Tys::STR, false);
        let error = self.world.tys.adt(utf8_error, &[]);
        let check_ty = self.world.tys.adt(res, &[string, error]);
        let base = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
        let end = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
        let offset = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
        let data = self.b.binary(BinaryOp::Iadd, base, offset);
        let len = self.b.binary(BinaryOp::Isub, end, start);
        let checked = self
            .call_std_non_generic_fn(from_utf8, &[(V::Pair(data, len), bytes)], check_ty, expr)?
            .ok_or(Error::Unsupported("UTF-8 validation", expr))?;
        let check = self.spill(checked, check_ty)?;
        let valid = self
            .variant_test(check, check_ty, ok)?
            .ok_or(Error::Unsupported("UTF-8 result tag", expr))?;
        let dest = self.spill(result, ret_ty)?;
        let rollback = self.b.create_block();
        let invalid = self.b.create_block();
        let done = self.b.create_block();
        self.b.brif(valid, done, &[], rollback, &[]);
        self.b.switch_to_block(rollback);
        self.b.store(MemFlags::aligned(8), start, addr, len_off as i32);
        let success = self
            .variant_test(dest, ret_ty, ok)?
            .ok_or(Error::Unsupported("text result tag", expr))?;
        self.b.brif(success, invalid, &[], done, &[]);
        self.b.switch_to_block(invalid);
        let error = self.simple_io_error("InvalidData", expr)?;
        let result = self.construct(ret_ty, err, &[error])?;
        self.store(dest, result, ret_ty)?;
        self.b.jump(done, &[]);
        self.b.switch_to_block(done);
        self.read(dest, ret_ty).map(Some)
    }

    pub(super) fn emit_io_read_to_string(&mut self, recv: (V, Ty), str_arg: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Result", true) != Some(self.world.tys.a(ret_ty)) {
            return Ok(None);
        }
        let res_def = self.world.tys.a(ret_ty);
        if self.world.tys.args_of(ret_ty).len() != 2 || self.world.tys.arg(ret_ty, 0) != Tys::USIZE {
            return Ok(None);
        }
        let err_ty = self.world.tys.arg(ret_ty, 1);
        let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
            return Ok(None);
        };
        let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
            return Ok(None);
        };
        if !self.can_emit_io_read_chunk(recv.1)? {
            return Ok(None);
        }
        let str_ty = self.world.tys.inner(str_arg.1);
        let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(str_ty)? else {
            return Ok(None);
        };
        let str_addr = self.scalar(str_arg.0, str_arg.1)?;
        let total_var = self.b.declare_var(Type::I64);
        let zero = self.b.iconst(Type::I64, 0);
        let chunk_sz = self.b.iconst(Type::I64, 4096);
        self.b.def_var(total_var, zero);
        let dest = self.dest(ret_ty)?;
        let hdr = self.b.create_block();
        let ok_bb = self.b.create_block();
        let err_bb = self.b.create_block();
        let done_ok = self.b.create_block();
        let exit = self.b.create_block();
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(hdr);
        if !self.emit_vec_grow(str_addr, ptr_off, cap_off, len_off, elem_ty, chunk_sz)? {
            return Ok(None);
        }
        let sptr = self.b.load(Type::Ptr, MemFlags::aligned(8), str_addr, ptr_off as i32);
        let slen = self.b.load(Type::I64, MemFlags::aligned(8), str_addr, len_off as i32);
        let scap = self.b.load(Type::I64, MemFlags::aligned(8), str_addr, cap_off as i32);
        let avail = self.b.binary(BinaryOp::Isub, scap, slen);
        let slen_p = self.b.cast(CastOp::Bitcast, Type::Ptr, slen);
        let dst_p = self.b.binary(BinaryOp::Iadd, sptr, slen_p);
        let Some(res) = self.emit_io_read_chunk(recv.0, recv.1, dst_p, avail, ret_ty, expr)? else {
            return Ok(None);
        };
        let rp = self.spill(res, ret_ty)?;
        let is_ok = self.variant_test(rp, ret_ty, ok_v)?.unwrap_or_else(|| self.b.iconst(Type::I8, 0));
        self.b.brif(is_ok, ok_bb, &[], err_bb, &[]);
        self.b.switch_to_block(ok_bb);
        let np = self.project_field_any(rp, ret_ty, ok_v, 0, expr)?;
        let nv = self.read(np, Tys::USIZE)?;
        let n = self.scalar(nv, Tys::USIZE)?;
        let got_zero = self.b.icmp(IntCC::Eq, n, zero);
        let adv_bb = self.b.create_block();
        self.b.brif(got_zero, done_ok, &[], adv_bb, &[]);
        self.b.switch_to_block(adv_bb);
        let new_len = self.b.binary(BinaryOp::Iadd, slen, n);
        self.b.store(MemFlags::aligned(8), new_len, str_addr, len_off as i32);
        let cur_tot = self.b.use_var(total_var);
        let new_tot = self.b.binary(BinaryOp::Iadd, cur_tot, n);
        self.b.def_var(total_var, new_tot);
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(err_bb);
        let ep = self.project_field_any(rp, ret_ty, err_v, 0, expr)?;
        let ev = self.read(ep, err_ty)?;
        let wrapped_err = self.construct(ret_ty, err_v, &[ev])?;
        if let Some(d) = dest {
            self.store(d, wrapped_err, ret_ty)?;
        }
        self.b.jump(exit, &[]);
        self.b.switch_to_block(done_ok);
        let tot = self.b.use_var(total_var);
        let ok_tot = self.construct(ret_ty, ok_v, &[V::Scalar(tot)])?;
        if let Some(d) = dest {
            self.store(d, ok_tot, ret_ty)?;
        }
        self.b.jump(exit, &[]);
        self.b.switch_to_block(exit);
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    pub(super) fn emit_io_read_until(&mut self, recv: (V, Ty), delim: Value, vec_arg: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        self.emit_read_until_impl(recv, delim, Some(vec_arg), ret_ty, expr)
    }

    fn emit_read_until_impl(&mut self, recv: (V, Ty), delim: Value, output: Option<(V, Ty)>, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Result", true) != Some(self.world.tys.a(ret_ty)) {
            return Ok(None);
        }
        let res_def = self.world.tys.a(ret_ty);
        if self.world.tys.args_of(ret_ty).len() != 2 || self.world.tys.arg(ret_ty, 0) != Tys::USIZE {
            return Ok(None);
        }
        let err_ty = self.world.tys.arg(ret_ty, 1);
        let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
            return Ok(None);
        };
        let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
            return Ok(None);
        };
        if !self.can_emit_io_read_chunk(recv.1)? {
            return Ok(None);
        }
        let target = if let Some(vec_arg) = output {
            let vec_ty = self.world.tys.inner(vec_arg.1);
            let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(vec_ty)? else {
                return Ok(None);
            };
            let vec_addr = self.scalar(vec_arg.0, vec_arg.1)?;
            Some((vec_addr, ptr_off, cap_off, len_off, elem_ty))
        } else {
            None
        };
        let total_var = self.b.declare_var(Type::I64);
        let zero = self.b.iconst(Type::I64, 0);
        let one = self.b.iconst(Type::I64, 1);
        self.b.def_var(total_var, zero);
        let dest = self.dest(ret_ty)?;
        let r_inner = self.world.tys.inner(recv.1);
        if let Some((box_off, pos_off, filled_off, inner_off, inner_ty)) = self.buf_reader_offsets(r_inner)? {
            let br_addr = self.scalar(recv.0, recv.1)?;
            let hdr = self.b.create_block();
            let refill_bb = self.b.create_block();
            let refill_ok = self.b.create_block();
            let scan_bb = self.b.create_block();
            let scan_loop = self.b.create_block();
            let scan_body = self.b.create_block();
            let scan_found = self.b.create_block();
            let scan_step = self.b.create_block();
            let copy_bb = self.b.create_block();
            let err_bb = self.b.create_block();
            let done_ok = self.b.create_block();
            let exit = self.b.create_block();
            self.b.jump(hdr, &[]);

            self.b.switch_to_block(hdr);
            let pos = self.b.load(Type::I64, MemFlags::aligned(8), br_addr, pos_off as i32);
            let filled = self.b.load(Type::I64, MemFlags::aligned(8), br_addr, filled_off as i32);
            let has_buf = self.b.icmp(IntCC::Ult, pos, filled);
            self.b.brif(has_buf, scan_bb, &[], refill_bb, &[]);

            self.b.switch_to_block(refill_bb);
            let data_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), br_addr, box_off as i32);
            let data_cap = self.b.load(Type::I64, MemFlags::aligned(8), br_addr, (box_off + 8) as i32);
            let ip = self.ptr_add(br_addr, inner_off);
            let (sub_val, sub_ty) = if self.world.tys.kind(inner_ty) == K::RefMut {
                (self.read(Place::Mem(ip, None), inner_ty)?, inner_ty)
            } else {
                (V::Scalar(ip), self.world.tys.reference(inner_ty, true))
            };
            let Some(res) = self.emit_io_read_chunk(sub_val, sub_ty, data_ptr, data_cap, ret_ty, expr)? else {
                return Ok(None);
            };
            let rp = self.spill(res, ret_ty)?;
            let is_ok = self.variant_test(rp, ret_ty, ok_v)?.unwrap_or_else(|| self.b.iconst(Type::I8, 0));
            self.b.brif(is_ok, refill_ok, &[], err_bb, &[]);

            self.b.switch_to_block(refill_ok);
            let np = self.project_field_any(rp, ret_ty, ok_v, 0, expr)?;
            let nv = self.read(np, Tys::USIZE)?;
            let n = self.scalar(nv, Tys::USIZE)?;
            self.b.store(MemFlags::aligned(8), zero, br_addr, pos_off as i32);
            self.b.store(MemFlags::aligned(8), n, br_addr, filled_off as i32);
            let got_zero = self.b.icmp(IntCC::Eq, n, zero);
            self.b.brif(got_zero, done_ok, &[], scan_bb, &[]);

            self.b.switch_to_block(scan_bb);
            let dptr = self.b.load(Type::Ptr, MemFlags::aligned(8), br_addr, box_off as i32);
            let spos = self.b.load(Type::I64, MemFlags::aligned(8), br_addr, pos_off as i32);
            let sfil = self.b.load(Type::I64, MemFlags::aligned(8), br_addr, filled_off as i32);
            let idx_var = self.b.declare_var(Type::I64);
            let hit_var = self.b.declare_var(Type::I8);
            let zero8 = self.b.iconst(Type::I8, 0);
            let one8 = self.b.iconst(Type::I8, 1);
            self.b.def_var(idx_var, spos);
            self.b.def_var(hit_var, zero8);
            self.b.jump(scan_loop, &[]);

            self.b.switch_to_block(scan_loop);
            let ci = self.b.use_var(idx_var);
            let in_r = self.b.icmp(IntCC::Ult, ci, sfil);
            self.b.brif(in_r, scan_body, &[], copy_bb, &[]);

            self.b.switch_to_block(scan_body);
            let cip = self.b.cast(CastOp::Bitcast, Type::Ptr, ci);
            let ca = self.b.binary(BinaryOp::Iadd, dptr, cip);
            let cb = self.b.load(Type::I8, MemFlags::aligned(1), ca, 0);
            let eq_d = self.b.icmp(IntCC::Eq, cb, delim);
            self.b.brif(eq_d, scan_found, &[], scan_step, &[]);

            self.b.switch_to_block(scan_found);
            let after_d = self.b.binary(BinaryOp::Iadd, ci, one);
            self.b.def_var(idx_var, after_d);
            self.b.def_var(hit_var, one8);
            self.b.jump(copy_bb, &[]);

            self.b.switch_to_block(scan_step);
            let next_i = self.b.binary(BinaryOp::Iadd, ci, one);
            self.b.def_var(idx_var, next_i);
            self.b.jump(scan_loop, &[]);

            self.b.switch_to_block(copy_bb);
            let end_i = self.b.use_var(idx_var);
            let chunk = self.b.binary(BinaryOp::Isub, end_i, spos);
            if let Some((vec_addr, ptr_off, cap_off, len_off, elem_ty)) = target {
                if !self.emit_vec_grow(vec_addr, ptr_off, cap_off, len_off, elem_ty, chunk)? {
                    return Ok(None);
                }
                let vptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vec_addr, ptr_off as i32);
                let vlen = self.b.load(Type::I64, MemFlags::aligned(8), vec_addr, len_off as i32);
                let vlp = self.b.cast(CastOp::Bitcast, Type::Ptr, vlen);
                let vdst = self.b.binary(BinaryOp::Iadd, vptr, vlp);
                let spp = self.b.cast(CastOp::Bitcast, Type::Ptr, spos);
                let ssrc = self.b.binary(BinaryOp::Iadd, dptr, spp);
                self.b.memcpy(vdst, ssrc, chunk);
                let new_vlen = self.b.binary(BinaryOp::Iadd, vlen, chunk);
                self.b.store(MemFlags::aligned(8), new_vlen, vec_addr, len_off as i32);
            }
            self.b.store(MemFlags::aligned(8), end_i, br_addr, pos_off as i32);
            let ct = self.b.use_var(total_var);
            let nt = self.b.binary(BinaryOp::Iadd, ct, chunk);
            self.b.def_var(total_var, nt);
            let did_hit = self.b.use_var(hit_var);
            let hit_b = self.b.icmp(IntCC::Ne, did_hit, zero8);
            self.b.brif(hit_b, done_ok, &[], hdr, &[]);

            self.b.switch_to_block(err_bb);
            let ep = self.project_field_any(rp, ret_ty, err_v, 0, expr)?;
            let ev = self.read(ep, err_ty)?;
            let wrapped_err = self.construct(ret_ty, err_v, &[ev])?;
            if let Some(d) = dest {
                self.store(d, wrapped_err, ret_ty)?;
            }
            self.b.jump(exit, &[]);

            self.b.switch_to_block(done_ok);
            let tot = self.b.use_var(total_var);
            let ok_tot = self.construct(ret_ty, ok_v, &[V::Scalar(tot)])?;
            if let Some(d) = dest {
                self.store(d, ok_tot, ret_ty)?;
            }
            self.b.jump(exit, &[]);

            self.b.switch_to_block(exit);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }
        let Some((vec_addr, ptr_off, cap_off, len_off, elem_ty)) = target else {
            return crate::unsupported("skip_until needs a buffered reader", expr);
        };
        let byte_slot = self.slot(1, 1)?;
        let hdr = self.b.create_block();
        let ok_bb = self.b.create_block();
        let adv_bb = self.b.create_block();
        let err_bb = self.b.create_block();
        let done_ok = self.b.create_block();
        let exit = self.b.create_block();
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(hdr);
        let Some(res) = self.emit_io_read_chunk(recv.0, recv.1, byte_slot, one, ret_ty, expr)? else {
            return Ok(None);
        };
        let rp = self.spill(res, ret_ty)?;
        let is_ok = self.variant_test(rp, ret_ty, ok_v)?.unwrap_or_else(|| self.b.iconst(Type::I8, 0));
        self.b.brif(is_ok, ok_bb, &[], err_bb, &[]);
        self.b.switch_to_block(ok_bb);
        let np = self.project_field_any(rp, ret_ty, ok_v, 0, expr)?;
        let nv = self.read(np, Tys::USIZE)?;
        let n = self.scalar(nv, Tys::USIZE)?;
        let got_zero = self.b.icmp(IntCC::Eq, n, zero);
        self.b.brif(got_zero, done_ok, &[], adv_bb, &[]);
        self.b.switch_to_block(adv_bb);
        if !self.emit_vec_grow(vec_addr, ptr_off, cap_off, len_off, elem_ty, one)? {
            return Ok(None);
        }
        let b = self.b.load(Type::I8, MemFlags::aligned(1), byte_slot, 0);
        let vptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vec_addr, ptr_off as i32);
        let vlen = self.b.load(Type::I64, MemFlags::aligned(8), vec_addr, len_off as i32);
        let vlp = self.b.cast(CastOp::Bitcast, Type::Ptr, vlen);
        let vdst = self.b.binary(BinaryOp::Iadd, vptr, vlp);
        self.b.store(MemFlags::aligned(1), b, vdst, 0);
        let new_vlen = self.b.binary(BinaryOp::Iadd, vlen, one);
        self.b.store(MemFlags::aligned(8), new_vlen, vec_addr, len_off as i32);
        let cur_tot = self.b.use_var(total_var);
        let new_tot = self.b.binary(BinaryOp::Iadd, cur_tot, one);
        self.b.def_var(total_var, new_tot);
        let is_d = self.b.icmp(IntCC::Eq, b, delim);
        self.b.brif(is_d, done_ok, &[], hdr, &[]);
        self.b.switch_to_block(err_bb);
        let ep = self.project_field_any(rp, ret_ty, err_v, 0, expr)?;
        let ev = self.read(ep, err_ty)?;
        let wrapped_err = self.construct(ret_ty, err_v, &[ev])?;
        if let Some(d) = dest {
            self.store(d, wrapped_err, ret_ty)?;
        }
        self.b.jump(exit, &[]);
        self.b.switch_to_block(done_ok);
        let tot = self.b.use_var(total_var);
        let ok_tot = self.construct(ret_ty, ok_v, &[V::Scalar(tot)])?;
        if let Some(d) = dest {
            self.store(d, ok_tot, ret_ty)?;
        }
        self.b.jump(exit, &[]);
        self.b.switch_to_block(exit);
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }
}

struct CharEscapeDebugLayout {
    data_off: u64,
    start_off: u64,
    end_off: u64,
}

struct RangeInclusiveCharOffsets {
    start_off: u64,
    end_off: u64,
    exhausted_off: u64,
}

const RWLOCK_DEBUG_WRITE_LOCKED: u128 = 0x3fff_ffff;
const CHAR_ESCAPE_LITERAL_START: u128 = 128;

impl<'a> Lower<'a> {
    pub(super) fn try_lower_regex_stdlib(&mut self, def: u32, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let name = self.world.name(def).to_string();
        match name.as_str() {
            "write_str" if values.len() == 2 => self.try_lower_write_str_through_ref(values, ret_ty, expr),
            "escape_debug" | "escape_default" if values.len() == 1 && values[0].1 == Tys::CHAR => {
                self.try_lower_char_escape(values[0].0, ret_ty)
            }
            "into" if values.len() == 1 => self.try_lower_string_into_bytes(values[0], ret_ty, expr),
            "fmt" if values.len() == 2 && self.world.is_debug_fmt_method(def) => {
                self.try_lower_inclusive_rwlock_debug(values[0], values[1], ret_ty, expr)
            }
            _ => Ok(None),
        }
    }

    pub(super) fn try_lower_debug_fmt_extra(&mut self, recv: (V, Ty), fmt: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if let Some(v) = self.try_lower_inclusive_rwlock_debug(recv, fmt, ret_ty, expr)? {
            return Ok(Some(v));
        }
        self.try_lower_debug_fmt(recv, fmt, ret_ty, 0, expr)
    }

    fn fmt_result_ty(&mut self, ty: Ty) -> bool {
        self.world.tys.kind(ty) == K::Adt && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ty))
    }

    #[inline(never)]
    pub(super) fn case_display(&mut self, receiver: (V, Ty), fmt: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let iter = self.world.tys.inner(receiver.1);
        let Some(abi) = self.fmt_write_str_abi(self.world.tys.inner(fmt.1), expr)? else {
            return Ok(None);
        };
        let opt = self
            .world
            .prelude_def("Option", true)
            .ok_or(Error::Unsupported("case iterator option", expr))?;
        let some = self
            .adt_variant_by_name(opt, "Some")
            .ok_or(Error::Unsupported("case iterator variant", expr))?;
        let opt_ty = self.world.tys.adt(opt, &[Tys::CHAR]);
        let layout = self.lay(iter)?;
        let copy = self.slot(layout.size, layout.align)?;
        let source = self.scalar(receiver.0, receiver.1)?;
        let size = self.b.iconst(Type::I64, layout.size as u128);
        self.b.memcpy(copy, source, size);
        let buf = self.slot(3 * 4, 1)?;
        let len = self.b.declare_var(Type::I64);
        let zero = self.b.iconst(Type::I64, 0);
        self.b.def_var(len, zero);
        let head = self.b.create_block();
        let encode = self.b.create_block();
        let done = self.b.create_block();
        self.b.jump(head, &[]);
        self.b.switch_to_block(head);
        let item = self
            .emit_iter_next(copy, iter, opt_ty, expr)?
            .ok_or(Error::Unsupported("case iterator", expr))?;
        let place = self.spill(item, opt_ty)?;
        let present = self
            .variant_test(place, opt_ty, some)?
            .ok_or(Error::Unsupported("case iterator tag", expr))?;
        self.b.brif(present, encode, &[], done, &[]);
        self.b.switch_to_block(encode);
        let field = self.project_field_any(place, opt_ty, some, 0, expr)?;
        let value = self.read(field, Tys::CHAR)?;
        let ch = self.scalar(value, Tys::CHAR)?;
        let n = self.b.use_var(len);
        let off = self.b.cast(CastOp::Bitcast, Type::Ptr, n);
        let out = self.b.binary(BinaryOp::Iadd, buf, off);
        let width = self.emit_encode_utf8_char(ch, out);
        let next = self.b.binary(BinaryOp::Iadd, n, width);
        self.b.def_var(len, next);
        self.b.jump(head, &[]);
        self.b.switch_to_block(done);
        let n = self.b.use_var(len);
        let text = self.world.tys.reference(Tys::STR, false);
        self.call_args(&abi, &[fmt, (V::Pair(buf, n), text)], ret_ty).map(Some)
    }

    pub(super) fn fmt_write_str_abi(&mut self, fmt_inner: Ty, expr: u32) -> R<Option<std::sync::Arc<super::FnAbi>>> {
        if self.world.tys.kind(fmt_inner) != K::Adt || self.world.name(self.world.tys.a(fmt_inner)) != "Formatter" {
            return Ok(None);
        }
        let Some(&(ws_def, _)) = self.world.ext_methods(fmt_inner, "write_str", true).first() else {
            return Ok(None);
        };
        let args = if let Some(kinds) = self.world.param_kinds(ws_def) {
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
        self.abi_for(ws_def, args, expr).map(Some)
    }

    fn try_lower_write_str_through_ref(&mut self, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let recv_ty = values[0].1;
        if self.world.tys.kind(recv_ty) != K::RefMut || !self.fmt_result_ty(ret_ty) {
            return Ok(None);
        }
        let mid = self.world.tys.inner(recv_ty);
        if self.world.tys.kind(mid) == K::Adt
            && self.world.prelude_def("String", true) == Some(self.world.tys.a(mid))
            && self.world.tys.kind(values[1].1) == K::Ref
            && self.world.tys.inner(values[1].1) == Tys::STR
            && let Some((ptr_off, cap_off, len_off, _)) = self.vec_field_offsets(mid)?
            && let Some(ok_v) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "Ok")
        {
            let saddr = self.scalar(values[0].0, recv_ty)?;
            let (buf, len) = self.pair(values[1].0, values[1].1)?;
            self.emit_vec_extend_bytes(saddr, ptr_off, cap_off, len_off, buf, len)?;
            return self.construct(ret_ty, ok_v, &[V::Zst]).map(Some);
        }
        if self.world.tys.kind(mid) != K::RefMut || !matches!(self.lay(mid)?.repr, Repr::Scalar(_)) {
            return Ok(None);
        }
        let target = self.world.tys.inner(mid);
        let resolved = if self.world.tys.kind(target) == K::Adt && self.world.name(self.world.tys.a(target)) == "Formatter" {
            None
        } else if self.world.tys.kind(target) == K::RefMut
            || (self.world.tys.kind(target) == K::Adt && self.world.prelude_def("String", true) == Some(self.world.tys.a(target)))
        {
            Some(None)
        } else if let Some(method) = self
            .world
            .path_def("core::fmt::Write")
            .and_then(|t| self.world.trait_method(t, "write_str"))
            && let Some((impl_fn, rlist)) = self.world.resolve_trait_call(method, &[target])
            && let rargs = self.world.tys.tuple(&rlist)
            && (!self.world.ext.def_src.contains_key(&impl_fn) || self.world.ext_mono(impl_fn, rargs).is_some())
        {
            Some(Some((impl_fn, rargs)))
        } else {
            return Ok(None);
        };
        let addr = self.scalar(values[0].0, recv_ty)?;
        let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
        let args = [(V::Scalar(inner_ptr), mid), values[1]];
        match resolved {
            None => {
                let Some(abi) = self.fmt_write_str_abi(target, expr)? else {
                    return Ok(None);
                };
                self.call_args(&abi, &args, ret_ty).map(Some)
            }
            Some(None) => self.try_lower_write_str_through_ref(&args, ret_ty, expr),
            Some(Some((impl_fn, rargs))) => {
                let abi = self.abi_for(impl_fn, rargs, expr)?;
                self.call_args(&abi, &args, ret_ty).map(Some)
            }
        }
    }

    fn try_lower_string_into_bytes(&mut self, (value, ty): (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if self.world.tys.kind(ty) != K::Adt || self.world.prelude_def("String", true) != Some(self.world.tys.a(ty)) {
            return Ok(None);
        }
        if !matches!(self.vec_field_offsets(ret_ty)?, Some((_, _, _, elem)) if elem == Tys::U8) {
            return Ok(None);
        }
        let place = self.spill(value, ty)?;
        let addr = self.place_addr(place, ty, expr)?;
        self.canonical_owned(addr, ret_ty).map(Some)
    }

    fn can_binary_search_cmp_ty(&mut self, ty: Ty) -> R<bool> {
        if self.can_inline_cmp_ty(ty)? || (self.world.tys.kind(ty) == K::Array && self.world.tys.inner(ty) == Tys::U8) {
            return Ok(true);
        }
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(false);
        }
        let Some(cmp) = self
            .world
            .path_def("core::cmp::Ord")
            .and_then(|t| self.world.trait_method(t, "cmp"))
        else {
            return Ok(false);
        };
        let Some((impl_fn, rlist)) = self.world.resolve_trait_call(cmp, &[ty]) else {
            return Ok(false);
        };
        let rargs = self.world.tys.tuple(&rlist);
        Ok(!self.world.ext.def_src.contains_key(&impl_fn) || self.world.ext_mono(impl_fn, rargs).is_some())
    }

    pub(super) fn char_escape_debug_layout_ok(&mut self, ty: Ty) -> R<bool> {
        Ok(self.char_escape_debug_layout(ty)?.is_some())
    }

    fn char_escape_debug_layout(&mut self, ty: Ty) -> R<Option<CharEscapeDebugLayout>> {
        if self.world.tys.kind(ty) != K::Adt || self.world.path_small(self.world.tys.a(ty)) != "core::char::EscapeDebug" {
            return Ok(None);
        }
        self.world.load_adt(self.world.tys.a(ty));
        let (lay, ftys) = self.field_layout(ty, NONE)?;
        if ftys.len() != 1 || self.world.tys.kind(ftys[0]) != K::Adt {
            return Ok(None);
        }
        let inner_ty = ftys[0];
        self.world.load_adt(self.world.tys.a(inner_ty));
        let (Some((data_rel, _)), Some((alive_rel, alive_ty))) = (
            self.adt_field_by_name(inner_ty, "data")?,
            self.adt_field_by_name(inner_ty, "alive")?,
        ) else {
            return Ok(None);
        };
        let (Some((start_rel, _)), Some((end_rel, _))) =
            (self.adt_field_by_name(alive_ty, "start")?, self.adt_field_by_name(alive_ty, "end")?)
        else {
            return Ok(None);
        };
        let base = lay.offsets[0];
        Ok(Some(CharEscapeDebugLayout {
            data_off: base + data_rel,
            start_off: base + alive_rel + start_rel,
            end_off: base + alive_rel + end_rel,
        }))
    }

    fn emit_char_range_flag(&mut self, cp: Value, lo: u128, hi: u128) -> Value {
        let c_lo = self.b.iconst(Type::I32, lo);
        let c_hi = self.b.iconst(Type::I32, hi);
        let ge = self.b.icmp(IntCC::Uge, cp, c_lo);
        let le = self.b.icmp(IntCC::Ule, cp, c_hi);
        self.b.binary(BinaryOp::Band, ge, le)
    }

    fn emit_char_printable_flag(&mut self, cp: Value) -> Value {
        let ascii = self.emit_char_range_flag(cp, 0x20, 0x7e);
        let mut escaped = self.emit_char_range_flag(cp, 0, 0xa0);
        for (lo, hi) in [
            (0xad, 0xad),
            (0x300, 0x36f),
            (0x2000, 0x200f),
            (0x2028, 0x202f),
            (0x205f, 0x206f),
            (0x3000, 0x3000),
            (0xe000, 0xf8ff),
            (0xfeff, 0xfeff),
            (0xf0000, 0x10ffff),
        ] {
            let in_range = self.emit_char_range_flag(cp, lo, hi);
            escaped = self.b.binary(BinaryOp::Bor, escaped, in_range);
        }
        let one = self.b.iconst(Type::I8, 1);
        let printable = self.b.binary(BinaryOp::Bxor, escaped, one);
        self.b.binary(BinaryOp::Bor, ascii, printable)
    }

    fn emit_unicode_escape_into(&mut self, cp: Value, dst: Value) -> Value {
        for (index, byte) in b"\\u{".iter().copied().enumerate() {
            let v = self.b.iconst(Type::I8, byte as u128);
            self.b.store(MemFlags::aligned(1), v, dst, index as i32);
        }
        let mut pos = self.b.iconst(Type::I64, 3);
        let mut started = self.b.iconst(Type::I8, 0);
        let zero32 = self.b.iconst(Type::I32, 0);
        let mask = self.b.iconst(Type::I32, 0xf);
        let ten = self.b.iconst(Type::I32, 10);
        let digit_base = self.b.iconst(Type::I32, b'0' as u128);
        let alpha_base = self.b.iconst(Type::I32, (b'a' - 10) as u128);
        for shift in [20u128, 16, 12, 8, 4, 0] {
            let amount = self.b.iconst(Type::I32, shift);
            let shifted = self.b.binary(BinaryOp::Ushr, cp, amount);
            let nib = self.b.binary(BinaryOp::Band, shifted, mask);
            let nonzero = self.b.icmp(IntCC::Ne, nib, zero32);
            started = self.b.binary(BinaryOp::Bor, started, nonzero);
            let emit = if shift == 0 { self.b.iconst(Type::I8, 1) } else { started };
            let is_digit = self.b.icmp(IntCC::Ult, nib, ten);
            let as_digit = self.b.binary(BinaryOp::Iadd, nib, digit_base);
            let as_alpha = self.b.binary(BinaryOp::Iadd, nib, alpha_base);
            let picked = self.b.select(is_digit, as_digit, as_alpha);
            let byte = self.b.cast(CastOp::Trunc, Type::I8, picked);
            let pos_ptr = self.b.cast(CastOp::Bitcast, Type::Ptr, pos);
            let at = self.b.binary(BinaryOp::Iadd, dst, pos_ptr);
            self.b.store(MemFlags::aligned(1), byte, at, 0);
            let step = self.b.cast(CastOp::Zext, Type::I64, emit);
            pos = self.b.binary(BinaryOp::Iadd, pos, step);
        }
        let close = self.b.iconst(Type::I8, b'}' as u128);
        let pos_ptr = self.b.cast(CastOp::Bitcast, Type::Ptr, pos);
        let at = self.b.binary(BinaryOp::Iadd, dst, pos_ptr);
        self.b.store(MemFlags::aligned(1), close, at, 0);
        let one = self.b.iconst(Type::I64, 1);
        self.b.binary(BinaryOp::Iadd, pos, one)
    }

    fn try_lower_char_escape(&mut self, ch_val: V, ret_ty: Ty) -> R<Option<V>> {
        let (l, default) = if let Some(l) = self.char_escape_debug_layout(ret_ty)? {
            (l, false)
        } else if let Some(ed) = self.escape_default_offsets(ret_ty)?
            && ed.item == Tys::CHAR
        {
            (
                CharEscapeDebugLayout {
                    data_off: ed.data_off,
                    start_off: ed.start_off,
                    end_off: ed.end_off,
                },
                true,
            )
        } else {
            return Ok(None);
        };
        let ch = self.scalar(ch_val, Tys::CHAR)?;
        let lay = self.lay(ret_ty)?;
        let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
        let zero8 = self.b.iconst(Type::I8, 0);
        let slot_size = self.b.iconst(Type::I64, lay.size.max(1) as u128);
        self.b.memset(slot, zero8, slot_size);
        let data = self.ptr_add(slot, l.data_off);
        let raw_bb = self.b.create_block();
        let esc2_bb = self.b.create_block();
        let esc2_ch = self.b.append_block_param(esc2_bb, Type::I8);
        let uni_bb = self.b.create_block();
        let bytes_bb = self.b.create_block();
        let bytes_len = self.b.append_block_param(bytes_bb, Type::I64);
        let done_bb = self.b.create_block();
        for (raw, esc) in [
            (0u128, b'0'),
            (9, b't'),
            (13, b'r'),
            (10, b'n'),
            (0x5c, 0x5c),
            (0x27, 0x27),
            (0x22, 0x22),
        ] {
            if default && raw == 0 {
                continue;
            }
            let next = self.b.create_block();
            let want = self.b.iconst(Type::I32, raw);
            let eq = self.b.icmp(IntCC::Eq, ch, want);
            let esc_byte = self.b.iconst(Type::I8, esc as u128);
            self.b.brif(eq, esc2_bb, &[esc_byte], next, &[]);
            self.b.switch_to_block(next);
        }
        let printable = if default {
            self.emit_char_range_flag(ch, 0x20, 0x7e)
        } else {
            self.emit_char_printable_flag(ch)
        };
        self.b.brif(printable, raw_bb, &[], uni_bb, &[]);

        self.b.switch_to_block(raw_bb);
        if default {
            let byte = self.b.cast(CastOp::Trunc, Type::I8, ch);
            self.b.store(MemFlags::aligned(1), byte, data, 0);
            let one = self.b.iconst(Type::I64, 1);
            self.b.jump(bytes_bb, &[one]);
        } else {
            self.b.store(MemFlags::aligned(4), ch, data, 0);
            let marker = self.b.iconst(Type::I8, CHAR_ESCAPE_LITERAL_START);
            let marker_end = self.b.iconst(Type::I8, CHAR_ESCAPE_LITERAL_START + 1);
            self.b.store(MemFlags::aligned(1), marker, slot, l.start_off as i32);
            self.b.store(MemFlags::aligned(1), marker_end, slot, l.end_off as i32);
            self.b.jump(done_bb, &[]);
        }

        self.b.switch_to_block(esc2_bb);
        let backslash = self.b.iconst(Type::I8, 0x5c);
        self.b.store(MemFlags::aligned(1), backslash, data, 0);
        self.b.store(MemFlags::aligned(1), esc2_ch, data, 1);
        let two = self.b.iconst(Type::I64, 2);
        self.b.jump(bytes_bb, &[two]);

        self.b.switch_to_block(uni_bb);
        let uni_len = self.emit_unicode_escape_into(ch, data);
        self.b.jump(bytes_bb, &[uni_len]);

        self.b.switch_to_block(bytes_bb);
        let end8 = self.b.cast(CastOp::Trunc, Type::I8, bytes_len);
        self.b.store(MemFlags::aligned(1), end8, slot, l.end_off as i32);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        self.canonical_owned(slot, ret_ty).map(Some)
    }

    pub(super) fn is_case_iter(&self, ty: Ty) -> bool {
        self.world.tys.kind(ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(ty)).as_str(),
                "core::char::ToLowercase" | "core::char::ToUppercase"
            )
    }

    pub(super) fn try_lower_char_escape_debug_display(
        &mut self,
        (recv_val, recv_ty): (V, Ty),
        (fmt_val, fmt_ty): (V, Ty),
        ret_ty: Ty,
        expr: u32,
    ) -> R<Option<V>> {
        let self_ty = self.world.tys.inner(recv_ty);
        let Some(l) = self.char_escape_debug_layout(self_ty)? else {
            return Ok(None);
        };
        let fmt_inner = self.world.tys.inner(fmt_ty);
        let Some(abi) = self.fmt_write_str_abi(fmt_inner, expr)? else {
            return Ok(None);
        };
        let addr = self.scalar(recv_val, recv_ty)?;
        let start8 = self.b.load(Type::I8, MemFlags::aligned(1), addr, l.start_off as i32);
        let end8 = self.b.load(Type::I8, MemFlags::aligned(1), addr, l.end_off as i32);
        let marker = self.b.iconst(Type::I8, CHAR_ESCAPE_LITERAL_START);
        let is_literal = self.b.icmp(IntCC::Eq, start8, marker);
        let join = self.b.create_block();
        let join_ptr = self.b.append_block_param(join, Type::Ptr);
        let join_len = self.b.append_block_param(join, Type::I64);
        let bytes_bb = self.b.create_block();
        let char_bb = self.b.create_block();
        self.b.brif(is_literal, char_bb, &[], bytes_bb, &[]);

        self.b.switch_to_block(bytes_bb);
        let start = self.b.cast(CastOp::Zext, Type::I64, start8);
        let end = self.b.cast(CastOp::Zext, Type::I64, end8);
        let base = self.ptr_add(addr, l.data_off);
        let start_ptr = self.b.cast(CastOp::Bitcast, Type::Ptr, start);
        let data_ptr = self.b.binary(BinaryOp::Iadd, base, start_ptr);
        let data_len = self.b.binary(BinaryOp::Isub, end, start);
        self.b.jump(join, &[data_ptr, data_len]);

        self.b.switch_to_block(char_bb);
        let ch = self.b.load(Type::I32, MemFlags::aligned(4), addr, l.data_off as i32);
        let buf = self.slot(4, 1)?;
        let len = self.emit_encode_utf8_char(ch, buf);
        self.b.jump(join, &[buf, len]);

        self.b.switch_to_block(join);
        let str_ref_ty = self.world.tys.reference(Tys::STR, false);
        self.call_args(&abi, &[(fmt_val, fmt_ty), (V::Pair(join_ptr, join_len), str_ref_ty)], ret_ty)
            .map(Some)
    }

    fn range_inclusive_char_offsets(&mut self, ty: Ty) -> R<Option<RangeInclusiveCharOffsets>> {
        if !self.is_range_inclusive_ty(ty) || self.world.tys.args_of(ty) != [Tys::CHAR] {
            return Ok(None);
        }
        let (Some((start_off, _)), Some((end_off, _)), Some((exhausted_off, _))) = (
            self.field_offset_by_name(ty, "start")?,
            self.field_offset_by_name(ty, "end")?,
            self.field_offset_by_name(ty, "exhausted")?,
        ) else {
            return Ok(None);
        };
        Ok(Some(RangeInclusiveCharOffsets {
            start_off,
            end_off,
            exhausted_off,
        }))
    }

    fn emit_range_inclusive_char_next(
        &mut self,
        iter_addr: Value,
        offsets: &RangeInclusiveCharOffsets,
        ret_ty: Ty,
        (some_v, none_v): (u32, u32),
    ) -> R<V> {
        let start = self.b.load(Type::I32, MemFlags::aligned(4), iter_addr, offsets.start_off as i32);
        let end = self.b.load(Type::I32, MemFlags::aligned(4), iter_addr, offsets.end_off as i32);
        let exhausted = self.b.load(Type::I8, MemFlags::aligned(1), iter_addr, offsets.exhausted_off as i32);
        let zero8 = self.b.iconst(Type::I8, 0);
        let live = self.b.icmp(IntCC::Eq, exhausted, zero8);
        let ordered = self.b.icmp(IntCC::Ule, start, end);
        let has = self.b.binary(BinaryOp::Band, live, ordered);
        let dest = self.dest(ret_ty)?;
        let some_bb = self.b.create_block();
        let none_bb = self.b.create_block();
        let join = self.b.create_block();
        self.b.brif(has, some_bb, &[], none_bb, &[]);

        self.b.switch_to_block(some_bb);
        let iterating = self.b.icmp(IntCC::Ult, start, end);
        let one = self.b.iconst(Type::I32, 1);
        let plus_one = self.b.binary(BinaryOp::Iadd, start, one);
        let gap_start = self.b.iconst(Type::I32, 0xd7ff);
        let gap_end = self.b.iconst(Type::I32, 0xe000);
        let at_gap = self.b.icmp(IntCC::Eq, start, gap_start);
        let stepped = self.b.select(at_gap, gap_end, plus_one);
        let next_start = self.b.select(iterating, stepped, start);
        self.b.store(MemFlags::aligned(4), next_start, iter_addr, offsets.start_off as i32);
        let one8 = self.b.iconst(Type::I8, 1);
        let done_now = self.b.binary(BinaryOp::Bxor, iterating, one8);
        self.b
            .store(MemFlags::aligned(1), done_now, iter_addr, offsets.exhausted_off as i32);
        let some_val = self.construct(ret_ty, some_v, &[V::Scalar(start)])?;
        if let Some(d) = dest {
            self.store(d, some_val, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(none_bb);
        let none_val = self.construct(ret_ty, none_v, &[])?;
        if let Some(d) = dest {
            self.store(d, none_val, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(join);
        match dest {
            Some(d) => self.read(d, ret_ty),
            None => Ok(V::Zst),
        }
    }

    pub(super) fn is_range_inclusive_ty(&mut self, ty: Ty) -> bool {
        if self.world.tys.kind(ty) != K::Adt || self.world.tys.args_of(ty).len() != 1 {
            return false;
        }
        let adt = self.world.tys.a(ty);
        self.world.lang_def("RangeInclusive") == Some(adt) || self.world.path_eq(adt, "core::ops::range::RangeInclusive")
    }

    fn fmt_debug_of_ref(&mut self, field: (V, Ty), fmt: (V, Ty), ret_ty: Ty, expr: u32) -> R<V> {
        let elem = self.world.tys.inner(field.1);
        if self.world.tys.kind(elem).is_int() {
            return self.debug_integer(field, fmt, ret_ty, expr);
        }
        if let Some(v) = self.try_lower_debug_fmt(field, fmt, ret_ty, 1, expr)? {
            return Ok(v);
        }
        let Some(method) = self
            .world
            .path_def("core::fmt::Debug")
            .and_then(|t| self.world.trait_method(t, "fmt"))
        else {
            return Err(Error::Unsupported("Debug::fmt", expr));
        };
        let args = self.world.tys.tuple(&[elem]);
        let abi = self.abi_for(method, args, expr)?;
        self.call_args(&abi, &[field, fmt], ret_ty)
    }

    fn fmt_chain_step(&mut self, value: V, ret_ty: Ty, err_v: u32, join: nanorust_ir::Block) -> R<()> {
        let scalar = self.scalar(value, ret_ty)?;
        let next = self.b.create_block();
        match self.variant_test(Place::Imm(scalar), ret_ty, err_v)? {
            Some(is_err) => self.b.brif(is_err, join, &[scalar], next, &[]),
            None => self.b.jump(next, &[]),
        }
        self.b.switch_to_block(next);
        Ok(())
    }

    fn try_lower_inclusive_rwlock_debug(&mut self, recv: (V, Ty), fmt: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if !self.world.tys.kind(recv.1).is_ref() || self.world.tys.kind(fmt.1) != K::RefMut || !self.fmt_result_ty(ret_ty) {
            return Ok(None);
        }
        let self_ty = self.world.tys.inner(recv.1);
        if self.is_range_inclusive_ty(self_ty) {
            return self.lower_range_inclusive_debug(recv, fmt, ret_ty, expr);
        }
        if self.world.tys.kind(self_ty) == K::Adt && self.world.path_small(self.world.tys.a(self_ty)) == "std::sync::poison::rwlock::RwLock"
        {
            return self.lower_rwlock_debug(recv, fmt, ret_ty, expr);
        }
        Ok(None)
    }

    fn lower_range_inclusive_debug(&mut self, recv: (V, Ty), fmt: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let self_ty = self.world.tys.inner(recv.1);
        let elem = self.world.tys.arg(self_ty, 0);
        if matches!(self.world.tys.kind(elem), K::Slice | K::Str | K::Dyn) {
            return Ok(None);
        }
        let (Some((start_off, _)), Some((end_off, _)), Some((exhausted_off, _))) = (
            self.field_offset_by_name(self_ty, "start")?,
            self.field_offset_by_name(self_ty, "end")?,
            self.field_offset_by_name(self_ty, "exhausted")?,
        ) else {
            return Ok(None);
        };
        let fmt_inner = self.world.tys.inner(fmt.1);
        let Some(abi) = self.fmt_write_str_abi(fmt_inner, expr)? else {
            return Ok(None);
        };
        let Repr::Scalar(result_sc) = self.lay(ret_ty)?.repr else {
            return Ok(None);
        };
        let res_def = self.world.tys.a(ret_ty);
        let (Some(ok_v), Some(err_v)) = (self.adt_variant_by_name(res_def, "Ok"), self.adt_variant_by_name(res_def, "Err")) else {
            return Ok(None);
        };
        let addr = self.scalar(recv.0, recv.1)?;
        let elem_ref = self.world.tys.reference(elem, false);
        let join = self.b.create_block();
        let output = self.b.append_block_param(join, ir_scalar(result_sc));
        let start_ptr = self.ptr_add(addr, start_off);
        let first = self.fmt_debug_of_ref((V::Scalar(start_ptr), elem_ref), fmt, ret_ty, expr)?;
        self.fmt_chain_step(first, ret_ty, err_v, join)?;
        let dots = self.emit_fmt_write_str(&abi, fmt.0, fmt.1, "..=", ret_ty)?;
        self.fmt_chain_step(dots, ret_ty, err_v, join)?;
        let end_ptr = self.ptr_add(addr, end_off);
        let last = self.fmt_debug_of_ref((V::Scalar(end_ptr), elem_ref), fmt, ret_ty, expr)?;
        self.fmt_chain_step(last, ret_ty, err_v, join)?;
        let exhausted = self.b.load(Type::I8, MemFlags::aligned(1), addr, exhausted_off as i32);
        let zero8 = self.b.iconst(Type::I8, 0);
        let is_exhausted = self.b.icmp(IntCC::Ne, exhausted, zero8);
        let exhausted_bb = self.b.create_block();
        let ok_bb = self.b.create_block();
        self.b.brif(is_exhausted, exhausted_bb, &[], ok_bb, &[]);
        self.b.switch_to_block(exhausted_bb);
        let tail = self.emit_fmt_write_str(&abi, fmt.0, fmt.1, " (exhausted)", ret_ty)?;
        let tail_sc = self.scalar(tail, ret_ty)?;
        self.b.jump(join, &[tail_sc]);
        self.b.switch_to_block(ok_bb);
        let ok = self.construct(ret_ty, ok_v, &[V::Zst])?;
        let ok_sc = self.scalar(ok, ret_ty)?;
        self.b.jump(join, &[ok_sc]);
        self.b.switch_to_block(join);
        Ok(Some(V::Scalar(output)))
    }

    fn lower_rwlock_debug(&mut self, recv: (V, Ty), fmt: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let self_ty = self.world.tys.inner(recv.1);
        let Some(rw) = self.rwlock_offsets(self_ty)? else {
            return Ok(None);
        };
        let fmt_inner = self.world.tys.inner(fmt.1);
        let Some(abi) = self.fmt_write_str_abi(fmt_inner, expr)? else {
            return Ok(None);
        };
        let Repr::Scalar(result_sc) = self.lay(ret_ty)?.repr else {
            return Ok(None);
        };
        let res_def = self.world.tys.a(ret_ty);
        let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
            return Ok(None);
        };
        let addr = self.scalar(recv.0, recv.1)?;
        let data_ref = self.world.tys.reference(rw.data_ty, false);
        let str_ref_ty = self.world.tys.reference(Tys::STR, false);
        let join = self.b.create_block();
        let output = self.b.append_block_param(join, ir_scalar(result_sc));
        let head = self.emit_fmt_write_str(&abi, fmt.0, fmt.1, "RwLock { data: ", ret_ty)?;
        self.fmt_chain_step(head, ret_ty, err_v, join)?;
        let state = self
            .b
            .load(Type::I32, MemFlags::aligned(4), addr, (rw.inner_off + rw.state_off) as i32);
        let mask = self.b.iconst(Type::I32, RWLOCK_DEBUG_WRITE_LOCKED);
        let masked = self.b.binary(BinaryOp::Band, state, mask);
        let locked = self.b.icmp(IntCC::Eq, masked, mask);
        let locked_bb = self.b.create_block();
        let open_bb = self.b.create_block();
        let data_done = self.b.create_block();
        let data_res = self.b.append_block_param(data_done, ir_scalar(result_sc));
        self.b.brif(locked, locked_bb, &[], open_bb, &[]);
        self.b.switch_to_block(locked_bb);
        let locked_res = self.emit_fmt_write_str(&abi, fmt.0, fmt.1, "<locked>", ret_ty)?;
        let locked_sc = self.scalar(locked_res, ret_ty)?;
        self.b.jump(data_done, &[locked_sc]);
        self.b.switch_to_block(open_bb);
        let data_ptr = self.ptr_add(addr, rw.data_off);
        let open_res = self.fmt_debug_of_ref((V::Scalar(data_ptr), data_ref), fmt, ret_ty, expr)?;
        let open_sc = self.scalar(open_res, ret_ty)?;
        self.b.jump(data_done, &[open_sc]);
        self.b.switch_to_block(data_done);
        self.fmt_chain_step(V::Scalar(data_res), ret_ty, err_v, join)?;
        let label = self.emit_fmt_write_str(&abi, fmt.0, fmt.1, ", poisoned: ", ret_ty)?;
        self.fmt_chain_step(label, ret_ty, err_v, join)?;
        let flag = self.b.load(Type::I8, MemFlags::aligned(1), addr, rw.poison_off as i32);
        let zero8 = self.b.iconst(Type::I8, 0);
        let poisoned = self.b.icmp(IntCC::Ne, flag, zero8);
        let true_data = self.data(b"true".to_vec());
        let false_data = self.data(b"false".to_vec());
        let true_ptr = self.b.data_addr(true_data, 0);
        let false_ptr = self.b.data_addr(false_data, 0);
        let true_len = self.b.iconst(Type::I64, 4);
        let false_len = self.b.iconst(Type::I64, 5);
        let word_ptr = self.b.select(poisoned, true_ptr, false_ptr);
        let word_len = self.b.select(poisoned, true_len, false_len);
        let word = self.call_args(&abi, &[(fmt.0, fmt.1), (V::Pair(word_ptr, word_len), str_ref_ty)], ret_ty)?;
        self.fmt_chain_step(word, ret_ty, err_v, join)?;
        let tail = self.emit_fmt_write_str(&abi, fmt.0, fmt.1, ", .. }", ret_ty)?;
        let tail_sc = self.scalar(tail, ret_ty)?;
        self.b.jump(join, &[tail_sc]);
        self.b.switch_to_block(join);
        Ok(Some(V::Scalar(output)))
    }
}
