use super::stdlib::DropState;
use super::{Lower, Place, V, ir_scalar};
use crate::ty::{K, Ty, Tys};
use crate::world::{DefKind, Encoding, NONE, Repr};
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

    pub(super) fn callable_unary_ret_ty(&mut self, f_ty: Ty) -> Option<Ty> {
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

    pub(super) fn filter_iter_offsets(&mut self, ty: Ty) -> R<Option<FilterIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path(adt);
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
        let p = self.world.path(adt);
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
        let p = self.world.path(adt);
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

    pub(super) fn str_bytes_iter_offsets(&mut self, ty: Ty) -> R<Option<StrBytesIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path(adt) != "core::str::iter::Bytes" {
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
        if self.world.path(adt) != "core::str::iter::Split" {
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
        if self.world.tys.kind(matcher_ty) != K::Adt || self.world.path(self.world.tys.a(matcher_ty)) != "core::str::pattern::CharSearcher"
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
        if self.world.path(adt) != "core::str::iter::Lines" {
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
        if self.world.tys.kind(matcher_ty) != K::Adt || self.world.path(self.world.tys.a(matcher_ty)) != "core::str::pattern::CharSearcher"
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
        if self.world.path(adt) != "core::iter::sources::repeat_n::RepeatN" {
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
        if self.world.path(adt) != "core::iter::adapters::peekable::Peekable" {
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
        let p = self.world.path(adt);
        let is_mut = match p.as_str() {
            "core::slice::iter::Chunks" | "core::slice::iter::ChunksExact" => false,
            "core::slice::iter::ChunksMut" | "core::slice::iter::ChunksExactMut" => true,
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
        }))
    }

    pub(super) fn windows_iter_offsets(&mut self, ty: Ty) -> R<Option<WindowsIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path(adt) != "core::slice::iter::Windows" {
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
        if self.world.path(adt) != "alloc::vec::splice::Splice" {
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

    pub(super) fn chars_iter_offsets(&mut self, ty: Ty) -> R<Option<CharsIterOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path(adt) != "core::str::iter::Chars" {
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
        if self.world.path(adt) != "core::str::iter::SplitWhitespace" {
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

    pub(super) fn can_emit_iter_next_back_extra(&mut self, ty: Ty) -> R<bool> {
        Ok(self.repeat_n_iter_offsets(ty)?.is_some()
            || self.chunks_iter_offsets(ty)?.is_some()
            || self.windows_iter_offsets(ty)?.is_some()
            || self.drain_iter_offsets(ty)?.is_some()
            || self.splice_iter_offsets(ty)?.is_some()
            || self.btree_iter_layout(ty)?.is_some())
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
        if self.repeat_n_iter_offsets(iter_ty)?.is_some() {
            return self.emit_iter_next_extra(iter_addr, iter_ty, ret_ty, some_v, none_v, expr);
        }
        if let Some(il) = self.btree_iter_layout(iter_ty)? {
            return self.emit_btree_iter_step(iter_addr, &il, true, ret_ty, expr);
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
        Ok(None)
    }

    pub(super) fn iter_item_ty_extra(&mut self, ty: Ty) -> R<Option<Ty>> {
        if let Some(d) = self.drain_iter_offsets(ty)? {
            return Ok(Some(d.elem_ty));
        }
        if let Some(sp) = self.splice_iter_offsets(ty)? {
            return Ok(Some(sp.drain.elem_ty));
        }
        if let Some(o) = self.once_iter_offsets(ty)? {
            return Ok(Some(o.elem_ty));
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
        if self.chars_iter_offsets(ty)?.is_some() {
            return Ok(Some(Tys::CHAR));
        }
        if let Some(il) = self.btree_iter_layout(ty)? {
            return Ok(Some(self.btree_iter_item_ty(&il)));
        }
        if let Some(pk) = self.peekable_iter_offsets(ty)?
            && self.iter_item_ty(pk.iter_ty)?.is_some()
        {
            return Ok(Some(pk.item_ty));
        }
        if let Some(b) = self.str_bytes_iter_offsets(ty)? {
            return self.iter_item_ty(b.inner_ty);
        }
        if self.str_split_char_iter_offsets(ty)?.is_some()
            || self.str_lines_iter_offsets(ty)?.is_some()
            || self.str_split_whitespace_iter_offsets(ty)?.is_some()
        {
            return Ok(Some(self.world.tys.reference(Tys::STR, false)));
        }
        if let Some(c) = self.copied_iter_offsets(ty)? {
            return Ok(Some(c.elem_ty));
        }
        if let Some(t) = self.take_iter_offsets(ty)? {
            return self.iter_item_ty(t.iter_ty);
        }
        if let Some(f) = self.filter_iter_offsets(ty)? {
            return self.iter_item_ty(f.iter_ty);
        }
        if let Some(m) = self.map_iter_offsets(ty)?
            && self.iter_item_ty(m.iter_ty)?.is_some()
            && let Some(out_ty) = self.callable_unary_ret_ty(m.f_ty)
        {
            return Ok(Some(out_ty));
        }
        Ok(None)
    }

    fn emit_decode_utf8_char(&mut self, p0: Value) -> (Value, Value) {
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
        if let Some(o) = self.once_iter_offsets(iter_ty)? {
            let inner_addr = self.ptr_add(iter_addr, o.inner_off);
            return self.emit_iter_next(inner_addr, o.inner_ty, ret_ty, expr);
        }
        if let Some(il) = self.btree_iter_layout(iter_ty)? {
            return self.emit_btree_iter_step(iter_addr, &il, false, ret_ty, expr);
        }
        if let Some(b) = self.str_bytes_iter_offsets(iter_ty)? {
            let inner_addr = self.ptr_add(iter_addr, b.inner_off);
            return self.emit_iter_next(inner_addr, b.inner_ty, ret_ty, expr);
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
                let pred_res = match self.world.tys.kind(f.pred_ty) {
                    K::Closure => self.call_closure_place(Place::Mem(pred_addr, None), f.pred_ty, &[pred_arg], expr)?,
                    K::FnPtr => {
                        let fv = self.read(Place::Mem(pred_addr, None), f.pred_ty)?;
                        self.call_fn_ptr_values(fv, f.pred_ty, &[pred_arg], Tys::BOOL, expr)?
                    }
                    K::FnDef => {
                        let fdef = self.world.tys.a(f.pred_ty);
                        let fargs = self.world.tys.args_small(f.pred_ty);
                        if let Some(v) = self.try_lower_std_call(fdef, &[pred_arg], Tys::BOOL, expr)? {
                            v
                        } else {
                            let fargs_ty = self.world.tys.tuple(&fargs);
                            let abi = self.abi_for(fdef, fargs_ty, expr)?;
                            self.call_args(&abi, &[pred_arg], Tys::BOOL)?
                        }
                    }
                    _ => return Ok(None),
                };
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
                                DefKind::Fn | DefKind::AssocFn => {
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
            let sval = self.construct(ret_ty, some_v, &[V::Pair(ptr, take)])?;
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
            let drain_addr = self.ptr_add(addr, sp.drain_off);
            let replace_addr = self.ptr_add(addr, sp.replace_off);
            let elem_lay = self.lay(elem_ty)?;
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
        if name == "discriminant"
            && values.len() == 1
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path(self.world.tys.a(ret_ty)) == "core::mem::Discriminant"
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
                self.world.path(self.world.tys.a(ret_ty)).as_str(),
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

        if rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && matches!(
                self.world.path(self.world.tys.a(self.world.tys.inner(recv_ty))).as_str(),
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
                if name == "peek"
                    && values.len() == 1
                    && self.world.tys.kind(ret_ty) == K::Adt
                    && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
                    && {
                        let er = self.world.tys.reference(elem_ty, false);
                        self.world.tys.args_of(ret_ty) == [er]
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
                    let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), dp, ptr_off as i32);
                    let sv = self.construct(ret_ty, some_v, &[V::Scalar(ptr)])?;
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
                    && self.is_inline_total_ord(elem_ty)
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
                    && self.is_inline_total_ord(elem_ty)
                    && let Some(some_v) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "Some")
                    && let Some(none_v) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "None")
                    && let Some(ord_def) = self.world.path_def("core::cmp::Ordering")
                    && let Some(less_v) = self.adt_variant_by_name(ord_def, "Less")
                {
                    let ord_ty = self.world.tys.adt(ord_def, &[]);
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
                        self.b.brif(has_rem, sift_init, &[], sift_done, &[]);
                        self.b.switch_to_block(sift_init);
                        let last_off_b = self.b.binary(BinaryOp::Imul, new_len, es);
                        let last_off = self.b.cast(CastOp::Bitcast, Type::Ptr, last_off_b);
                        let last_ptr = self.b.binary(BinaryOp::Iadd, buf, last_off);
                        self.b.memcpy(buf, last_ptr, es);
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
            if matches!(pred_k, K::Closure | K::FnPtr | K::FnDef)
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
                        let rem = self.emit_iter_len(iter_addr, iter_ty)?;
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
        if ((name == "replacen" && values.len() == 4 && values[3].1 == Tys::USIZE) || (name == "replace" && values.len() == 3))
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && (values[1].1 == Tys::CHAR || (self.world.tys.kind(values[1].1).is_ref() && self.world.tys.inner(values[1].1) == Tys::STR))
            && self.world.tys.kind(values[2].1).is_ref()
            && self.world.tys.inner(values[2].1) == Tys::STR
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("String", true) == Some(self.world.tys.a(ret_ty))
            && self.alloc_import("__rust_alloc").is_some()
            && self.alloc_import("__rust_realloc").is_some()
        {
            if let Some((vec_off, vec_ty)) = self.adt_field_by_name(ret_ty, "vec")?
                && let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(vec_ty)?
            {
                let (s_ptr, s_len) = self.pair(values[0].0, recv_ty)?;
                let (to_ptr, to_len) = self.pair(values[2].0, values[2].1)?;
                let count = if name == "replace" {
                    self.b.iconst(Type::I64, usize::MAX as u128)
                } else {
                    self.scalar(values[3].0, Tys::USIZE)?
                };
                let (pat_ptr, pat_len) = if values[1].1 == Tys::CHAR {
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
        if matches!(name.as_str(), "max" | "min" | "clamp") {
            let path = self.world.path(def);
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

        if matches!(name.as_str(), "chunks" | "chunks_mut")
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
        if matches!(name.as_str(), "chunks_exact" | "chunks_exact_mut")
            && values.len() == 2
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
                let rem_ptr = if elem_lay.size == 0 {
                    ptr
                } else {
                    let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                    let off = self.b.binary(BinaryOp::Imul, fst_len, es);
                    let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                    self.b.binary(BinaryOp::Iadd, ptr, off_p)
                };
                let lay = self.lay(ret_ty)?;
                let slot = self.slot(lay.size, lay.align)?;
                self.b.store(MemFlags::aligned(8), ptr, slot, ck.v_off as i32);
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
                    self.world.path(self.world.tys.a(it_ty)).as_str(),
                    "core::slice::iter::ChunksExact" | "core::slice::iter::ChunksExactMut"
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
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("String", true) == Some(self.world.tys.a(ret_ty))
            && let Some((out_ptr_off, out_cap_off, out_len_off, _)) = self.vec_field_offsets(ret_ty)?
            && self.alloc_import("__rust_alloc").is_some()
            && self.alloc_import("__rust_realloc").is_some()
        {
            let inner = self.world.tys.inner(values[0].1);
            let sep_pair = if self.world.tys.kind(values[1].1).is_ref() && self.world.tys.kind(self.world.tys.inner(values[1].1)) == K::Str
            {
                Some(self.pair(values[1].0, values[1].1)?)
            } else if self.world.tys.kind(values[1].1).is_ref()
                && let Some((sp_off, _, sl_off, _)) = self.vec_field_offsets(self.world.tys.inner(values[1].1))?
            {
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
                let elem_is_str_ref = self.world.tys.kind(elem_ty).is_ref() && self.world.tys.kind(self.world.tys.inner(elem_ty)) == K::Str;
                let elem_str_offs = if !elem_is_str_ref
                    && self.world.tys.kind(elem_ty) == K::Adt
                    && self.world.prelude_def("String", true) == Some(self.world.tys.a(elem_ty))
                {
                    self.vec_field_offsets(elem_ty)?
                } else {
                    None
                };
                if elem_is_str_ref || elem_str_offs.is_some() {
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
                    let total_sep = self.b.binary(BinaryOp::Imul, sep_count, sep_len);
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
                    let el_len1 = if elem_is_str_ref {
                        self.b.load(Type::I64, MemFlags::aligned(8), cel_p, 8)
                    } else {
                        let (_, _, loff, _) = elem_str_offs.expect("str offs");
                        self.b.load(Type::I64, MemFlags::aligned(8), cel_p, loff as i32)
                    };
                    let cur_tot = self.b.use_var(total_var);
                    let new_tot = self.b.binary(BinaryOp::Iadd, cur_tot, el_len1);
                    self.b.def_var(total_var, new_tot);
                    let cni = self.b.binary(BinaryOp::Iadd, ci, one);
                    self.b.def_var(ci_var, cni);
                    self.b.jump(calc_hdr, &[]);

                    self.b.switch_to_block(alloc_bb);
                    let total_bytes = self.b.use_var(total_var);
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
                    let (ep, el) = if elem_is_str_ref {
                        (
                            self.b.load(Type::Ptr, MemFlags::aligned(8), wel_p, 0),
                            self.b.load(Type::I64, MemFlags::aligned(8), wel_p, 8),
                        )
                    } else {
                        let (poff, _, loff, _) = elem_str_offs.expect("str offs");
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

    fn emit_slice_reverse_range(&mut self, ptr: Value, start: Value, end: Value, elem_size: u64, elem_align: u32) -> R<()> {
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
        if matches!(self.world.tys.kind(target_ty), K::Str | K::Slice | K::Dyn) {
            return Ok(None);
        }
        let Some(display_trait) = self.world.path_def("core::fmt::Display") else {
            return Ok(None);
        };
        let Some(fmt_method) = self.world.trait_method(display_trait, "fmt") else {
            return Ok(None);
        };
        let Some((impl_fn, rlist)) = self.world.resolve_trait_call(fmt_method, &[target_ty]) else {
            return Ok(None);
        };
        let rargs = self.world.tys.tuple(&rlist);
        if self.world.ext.def_src.contains_key(&impl_fn) && self.world.ext_mono(impl_fn, rargs).is_none() {
            return Ok(None);
        }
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
        let abi = self.abi_for(impl_fn, rargs, expr)?;
        let res = self.call_args(&abi, &[recv, (V::Scalar(fmt_slot), fmt_mut_ty)], res_ty)?;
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
