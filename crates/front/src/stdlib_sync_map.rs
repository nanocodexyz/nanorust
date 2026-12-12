use super::stdlib::DropState;
use super::{Lower, Place, V};
use crate::R;
use crate::ty::{K, Ty, Tys};
use crate::world::NONE;
use nanorust_ir::{AtomicOrdering, BinaryOp, CastOp, FloatCC, FuncId, IntCC, MemFlags, RmwOp, Type, Value};

pub(super) struct RawTableLayout {
    pub(super) elem_ty: Ty,
    pub(super) ctrl_off: u64,
    pub(super) mask_off: u64,
    pub(super) growth_off: u64,
    pub(super) items_off: u64,
}

pub(super) struct HashMapLayout {
    pub(super) k_ty: Ty,
    pub(super) v_ty: Ty,
    pub(super) s_ty: Ty,
    pub(super) kv_ty: Ty,
    pub(super) k_off: u64,
    pub(super) v_off: u64,
    pub(super) kv_size: u64,
    pub(super) kv_align: u64,
    pub(super) hb_off: u64,
    pub(super) tbl_off: u64,
    pub(super) ctrl_off: u64,
    pub(super) mask_off: u64,
    pub(super) growth_off: u64,
    pub(super) items_off: u64,
}

pub(super) struct HashMapOccupiedLayout {
    pub(super) v_ty: Ty,
    pub(super) kv_size: u64,
    pub(super) k_off: u64,
    pub(super) v_off: u64,
    pub(super) elem_ptr_off: u64,
    pub(super) table_off: u64,
}

pub(super) struct HashMapVacantLayout {
    pub(super) k_ty: Ty,
    pub(super) v_ty: Ty,
    pub(super) kv_size: u64,
    pub(super) k_off: u64,
    pub(super) v_off: u64,
    pub(super) hash_off: u64,
    pub(super) key_off: u64,
    pub(super) table_off: u64,
    pub(super) rt: RawTableLayout,
}

pub(super) struct RwLockOffsets {
    pub(super) inner_off: u64,
    pub(super) poison_off: u64,
    pub(super) data_off: u64,
    pub(super) state_off: u64,
    pub(super) notify_off: u64,
    pub(super) data_ty: Ty,
    pub(super) futex_ty: Ty,
}

pub(super) struct MutexOffsets {
    pub(super) inner_off: u64,
    pub(super) poison_off: u64,
    pub(super) data_off: u64,
    pub(super) futex_field_off: u64,
    pub(super) data_ty: Ty,
    pub(super) futex_ty: Ty,
}

impl<'a> Lower<'a> {
    pub(super) fn field_offset_by_name(&mut self, ty: Ty, field_name: &str) -> R<Option<(u64, Ty)>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if !self.world.load_adt(adt) {
            return Ok(None);
        }
        let (lay, ftys) = self.field_layout(ty, NONE)?;
        let fields = self.world.def_fields[adt as usize].clone();
        let Some(idx) = fields.iter().position(|f| self.world.syms.str(f.name) == field_name) else {
            return Ok(None);
        };
        Ok(Some((lay.offsets[idx], ftys[idx])))
    }

    fn rwlock_offsets(&mut self, ty: Ty) -> R<Option<RwLockOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path(adt) != "std::sync::poison::rwlock::RwLock" {
            return Ok(None);
        }
        let args = self.world.tys.args_of(ty);
        let Some(&data_ty) = args.first() else {
            return Ok(None);
        };
        if matches!(self.world.tys.kind(data_ty), K::Slice | K::Str | K::Dyn) {
            return Ok(None);
        }
        let Some((inner_off, futex_ty)) = self.field_offset_by_name(ty, "inner")? else {
            return Ok(None);
        };
        let Some((poison_off, _)) = self.field_offset_by_name(ty, "poison")? else {
            return Ok(None);
        };
        let Some((data_off, _)) = self.field_offset_by_name(ty, "data")? else {
            return Ok(None);
        };
        let Some((state_off, _)) = self.field_offset_by_name(futex_ty, "state")? else {
            return Ok(None);
        };
        let Some((notify_off, _)) = self.field_offset_by_name(futex_ty, "writer_notify")? else {
            return Ok(None);
        };
        Ok(Some(RwLockOffsets {
            inner_off,
            poison_off,
            data_off,
            state_off,
            notify_off,
            data_ty,
            futex_ty,
        }))
    }

    fn mutex_offsets(&mut self, ty: Ty) -> R<Option<MutexOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path(adt) != "std::sync::poison::mutex::Mutex" {
            return Ok(None);
        }
        let args = self.world.tys.args_of(ty);
        let Some(&data_ty) = args.first() else {
            return Ok(None);
        };
        if matches!(self.world.tys.kind(data_ty), K::Slice | K::Str | K::Dyn) {
            return Ok(None);
        }
        let Some((inner_off, futex_ty)) = self.field_offset_by_name(ty, "inner")? else {
            return Ok(None);
        };
        let Some((poison_off, _)) = self.field_offset_by_name(ty, "poison")? else {
            return Ok(None);
        };
        let Some((data_off, _)) = self.field_offset_by_name(ty, "data")? else {
            return Ok(None);
        };
        let Some((futex_field_off, _)) = self.field_offset_by_name(futex_ty, "futex")? else {
            return Ok(None);
        };
        Ok(Some(MutexOffsets {
            inner_off,
            poison_off,
            data_off,
            futex_field_off,
            data_ty,
            futex_ty,
        }))
    }

    fn raw_table_layout(&mut self, ty: Ty) -> R<Option<RawTableLayout>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path(adt) != "hashbrown::raw::RawTable" {
            return Ok(None);
        }
        let args = self.world.tys.args_of(ty);
        let Some(&elem_ty) = args.first() else {
            return Ok(None);
        };
        if let Some(&alloc_ty) = args.get(1) {
            let alloc_lay = self.lay(alloc_ty)?;
            if alloc_lay.size != 0 {
                return Ok(None);
            }
        }
        let Some((table_off, inner_ty)) = self.field_offset_by_name(ty, "table")? else {
            return Ok(None);
        };
        let Some((ctrl_off, _)) = self.field_offset_by_name(inner_ty, "ctrl")? else {
            return Ok(None);
        };
        let Some((mask_off, _)) = self.field_offset_by_name(inner_ty, "bucket_mask")? else {
            return Ok(None);
        };
        let Some((growth_off, _)) = self.field_offset_by_name(inner_ty, "growth_left")? else {
            return Ok(None);
        };
        let Some((items_off, _)) = self.field_offset_by_name(inner_ty, "items")? else {
            return Ok(None);
        };
        Ok(Some(RawTableLayout {
            elem_ty,
            ctrl_off: table_off + ctrl_off,
            mask_off: table_off + mask_off,
            growth_off: table_off + growth_off,
            items_off: table_off + items_off,
        }))
    }

    fn hash_map_layout(&mut self, ty: Ty) -> R<Option<HashMapLayout>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path(adt) != "std::collections::hash::map::HashMap" {
            return Ok(None);
        }
        let args = self.world.tys.args_of(ty).to_vec();
        if args.len() < 3 {
            return Ok(None);
        }
        let k_ty = args[0];
        let v_ty = args[1];
        let s_ty = args[2];
        let Some((base_off, hb_map_ty)) = self.field_offset_by_name(ty, "base")? else {
            return Ok(None);
        };
        let Some((hb_rel, _)) = self.field_offset_by_name(hb_map_ty, "hash_builder")? else {
            return Ok(None);
        };
        let Some((tbl_rel, raw_tbl_ty)) = self.field_offset_by_name(hb_map_ty, "table")? else {
            return Ok(None);
        };
        let Some(rt) = self.raw_table_layout(raw_tbl_ty)? else {
            return Ok(None);
        };
        let kv_ty = rt.elem_ty;
        if self.world.tys.kind(kv_ty) != K::Tuple || self.world.tys.args_of(kv_ty).len() != 2 {
            return Ok(None);
        }
        let (kv_lay, _) = self.field_layout(kv_ty, NONE)?;
        let tbl_off = base_off + tbl_rel;
        Ok(Some(HashMapLayout {
            k_ty,
            v_ty,
            s_ty,
            kv_ty,
            k_off: kv_lay.offsets[0],
            v_off: kv_lay.offsets[1],
            kv_size: kv_lay.size,
            kv_align: kv_lay.align.max(1) as u64,
            hb_off: base_off + hb_rel,
            tbl_off,
            ctrl_off: tbl_off + rt.ctrl_off,
            mask_off: tbl_off + rt.mask_off,
            growth_off: tbl_off + rt.growth_off,
            items_off: tbl_off + rt.items_off,
        }))
    }

    pub(super) fn is_hash_map(&mut self, ty: Ty) -> R<bool> {
        Ok(self.hash_map_layout(ty)?.is_some())
    }

    fn hashmap_occupied_layout(&mut self, ty: Ty) -> R<Option<HashMapOccupiedLayout>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path(adt) != "std::collections::hash::map::OccupiedEntry" {
            return Ok(None);
        }
        let Some((base_off, base_ty)) = self.field_offset_by_name(ty, "base")? else {
            return Ok(None);
        };
        let Some((elem_rel, bucket_ty)) = self.field_offset_by_name(base_ty, "elem")? else {
            return Ok(None);
        };
        let Some((ptr_rel, _)) = self.field_offset_by_name(bucket_ty, "ptr")? else {
            return Ok(None);
        };
        let Some((tbl_rel, tbl_ref_ty)) = self.field_offset_by_name(base_ty, "table")? else {
            return Ok(None);
        };
        if !self.world.tys.kind(tbl_ref_ty).is_ref() {
            return Ok(None);
        }
        let raw_tbl_ty = self.world.tys.inner(tbl_ref_ty);
        let Some(rt) = self.raw_table_layout(raw_tbl_ty)? else {
            return Ok(None);
        };
        let kv_ty = rt.elem_ty;
        if self.world.tys.kind(kv_ty) != K::Tuple || self.world.tys.args_of(kv_ty).len() != 2 {
            return Ok(None);
        }
        let v_ty = self.world.tys.arg(kv_ty, 1);
        let (kv_lay, _) = self.field_layout(kv_ty, NONE)?;
        Ok(Some(HashMapOccupiedLayout {
            v_ty,
            kv_size: kv_lay.size,
            k_off: kv_lay.offsets[0],
            v_off: kv_lay.offsets[1],
            elem_ptr_off: base_off + elem_rel + ptr_rel,
            table_off: base_off + tbl_rel,
        }))
    }

    fn hashmap_vacant_layout(&mut self, ty: Ty) -> R<Option<HashMapVacantLayout>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path(adt) != "std::collections::hash::map::VacantEntry" {
            return Ok(None);
        }
        let Some((base_off, base_ty)) = self.field_offset_by_name(ty, "base")? else {
            return Ok(None);
        };
        let Some((hash_rel, _)) = self.field_offset_by_name(base_ty, "hash")? else {
            return Ok(None);
        };
        let Some((key_rel, _)) = self.field_offset_by_name(base_ty, "key")? else {
            return Ok(None);
        };
        let Some((tbl_rel, tbl_ref_ty)) = self.field_offset_by_name(base_ty, "table")? else {
            return Ok(None);
        };
        if !self.world.tys.kind(tbl_ref_ty).is_ref() {
            return Ok(None);
        }
        let raw_tbl_ty = self.world.tys.inner(tbl_ref_ty);
        let Some(rt) = self.raw_table_layout(raw_tbl_ty)? else {
            return Ok(None);
        };
        let kv_ty = rt.elem_ty;
        if self.world.tys.kind(kv_ty) != K::Tuple || self.world.tys.args_of(kv_ty).len() != 2 {
            return Ok(None);
        }
        let k_ty = self.world.tys.arg(kv_ty, 0);
        let v_ty = self.world.tys.arg(kv_ty, 1);
        let (kv_lay, _) = self.field_layout(kv_ty, NONE)?;
        Ok(Some(HashMapVacantLayout {
            k_ty,
            v_ty,
            kv_size: kv_lay.size,
            k_off: kv_lay.offsets[0],
            v_off: kv_lay.offsets[1],
            hash_off: base_off + hash_rel,
            key_off: base_off + key_rel,
            table_off: base_off + tbl_rel,
            rt,
        }))
    }

    fn emit_hashmap_grow_if_needed(
        &mut self,
        map_ptr: Value,
        hm: &HashMapLayout,
        alloc_fn: FuncId,
        dealloc_fn: FuncId,
        expr: u32,
    ) -> R<Option<()>> {
        let k_ref_ty = self.world.tys.reference(hm.k_ty, false);
        let hb_addr = self.ptr_add(map_ptr, hm.hb_off);
        let growth = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.growth_off as i32);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let need_grow = self.b.icmp(IntCC::Eq, growth, zero64);
        let grow_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(need_grow, grow_bb, &[], done_bb, &[]);

        self.b.switch_to_block(grow_bb);
        self.b.set_cold(grow_bb);
        let old_ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, hm.ctrl_off as i32);
        let old_mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.mask_off as i32);
        let old_is_empty = self.b.icmp(IntCC::Eq, old_mask, zero64);
        let four64 = self.b.iconst(Type::I64, 4);
        let old_n = self.b.binary(BinaryOp::Iadd, old_mask, one64);
        let doubled_n = self.b.binary(BinaryOp::Ishl, old_n, one64);
        let new_n = self.b.select(old_is_empty, four64, doubled_n);
        let (new_ctrl, new_mask, init_growth) = self.emit_alloc_raw_table(alloc_fn, new_n, hm.kv_size, hm.kv_align);
        let new_growth_var = self.b.declare_var(Type::I64);
        self.b.def_var(new_growth_var, init_growth);
        let copy_old_bb = self.b.create_block();
        let commit_grow_bb = self.b.create_block();
        self.b.brif(old_is_empty, commit_grow_bb, &[], copy_old_bb, &[]);

        self.b.switch_to_block(copy_old_bb);
        let oi_var = self.b.declare_var(Type::I64);
        self.b.def_var(oi_var, zero64);
        let rehash_hdr = self.b.create_block();
        let rehash_body = self.b.create_block();
        let rehash_move = self.b.create_block();
        let rehash_step = self.b.create_block();
        let rehash_free = self.b.create_block();
        self.b.jump(rehash_hdr, &[]);
        self.b.switch_to_block(rehash_hdr);
        let oi = self.b.use_var(oi_var);
        let more = self.b.icmp(IntCC::Ult, oi, old_n);
        self.b.brif(more, rehash_body, &[], rehash_free, &[]);
        self.b.switch_to_block(rehash_body);
        let oi_p = self.b.cast(CastOp::Bitcast, Type::Ptr, oi);
        let otag_ptr = self.b.binary(BinaryOp::Iadd, old_ctrl, oi_p);
        let otag = self.b.load(Type::I8, MemFlags::aligned(1), otag_ptr, 0);
        let zero8 = self.b.iconst(Type::I8, 0);
        let is_full = self.b.icmp(IntCC::Sge, otag, zero8);
        self.b.brif(is_full, rehash_move, &[], rehash_step, &[]);
        self.b.switch_to_block(rehash_move);
        let old_bptr = self.emit_bucket_ptr(old_ctrl, oi, hm.kv_size);
        let old_kptr = self.ptr_add(old_bptr, hm.k_off);
        let Some(eh) = self.emit_compute_hash(hb_addr, hm.s_ty, V::Scalar(old_kptr), k_ref_ty, expr)? else {
            return Ok(None);
        };
        let shift57 = self.b.iconst(Type::I64, 57);
        let eh2_64 = self.b.binary(BinaryOp::Ushr, eh, shift57);
        let eh2 = self.b.cast(CastOp::Trunc, Type::I8, eh2_64);
        let (new_idx, _) = self.emit_probe_empty_or_deleted(new_ctrl, new_mask, eh);
        self.emit_set_ctrl(new_ctrl, new_mask, new_idx, eh2);
        if hm.kv_size > 0 {
            let new_bptr = self.emit_bucket_ptr(new_ctrl, new_idx, hm.kv_size);
            let sz_v = self.b.iconst(Type::I64, hm.kv_size as u128);
            self.b.memcpy(new_bptr, old_bptr, sz_v);
        }
        let cur_ng = self.b.use_var(new_growth_var);
        let dec_ng = self.b.binary(BinaryOp::Isub, cur_ng, one64);
        self.b.def_var(new_growth_var, dec_ng);
        self.b.jump(rehash_step, &[]);
        self.b.switch_to_block(rehash_step);
        let cur_oi = self.b.use_var(oi_var);
        let next_oi = self.b.binary(BinaryOp::Iadd, cur_oi, one64);
        self.b.def_var(oi_var, next_oi);
        self.b.jump(rehash_hdr, &[]);
        self.b.switch_to_block(rehash_free);
        let table_align = hm.kv_align.max(16);
        let (old_ctrl_off, old_alloc_size) = self.emit_raw_table_sizes(old_n, hm.kv_size, table_align);
        let old_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, old_ctrl_off);
        let old_base = self.b.binary(BinaryOp::Isub, old_ctrl, old_off_p);
        let align_v = self.b.iconst(Type::I64, table_align as u128);
        self.b.call(dealloc_fn, &[old_base, old_alloc_size, align_v], &[]);
        self.b.jump(commit_grow_bb, &[]);

        self.b.switch_to_block(commit_grow_bb);
        let final_ng = self.b.use_var(new_growth_var);
        self.b.store(MemFlags::aligned(8), new_ctrl, map_ptr, hm.ctrl_off as i32);
        self.b.store(MemFlags::aligned(8), new_mask, map_ptr, hm.mask_off as i32);
        self.b.store(MemFlags::aligned(8), final_ng, map_ptr, hm.growth_off as i32);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        Ok(Some(()))
    }

    fn emit_hashmap_reserve_for(
        &mut self,
        map_ptr: Value,
        hm: &HashMapLayout,
        additional: Value,
        alloc_fn: FuncId,
        dealloc_fn: FuncId,
        expr: u32,
    ) -> R<Option<()>> {
        let k_ref_ty = self.world.tys.reference(hm.k_ty, false);
        let hb_addr = self.ptr_add(map_ptr, hm.hb_off);
        let growth = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.growth_off as i32);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let need_grow = self.b.icmp(IntCC::Ugt, additional, growth);
        let grow_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(need_grow, grow_bb, &[], done_bb, &[]);

        self.b.switch_to_block(grow_bb);
        self.b.set_cold(grow_bb);
        let old_ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, hm.ctrl_off as i32);
        let old_mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.mask_off as i32);
        let cur_items = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.items_off as i32);
        let old_is_empty = self.b.icmp(IntCC::Eq, old_mask, zero64);
        let old_n = self.b.binary(BinaryOp::Iadd, old_mask, one64);
        let target_items = self.b.binary(BinaryOp::Iadd, cur_items, additional);
        let eight64 = self.b.iconst(Type::I64, 8);
        let seven64 = self.b.iconst(Type::I64, 7);
        let t8 = self.b.binary(BinaryOp::Imul, target_items, eight64);
        let tdiv = self.b.binary(BinaryOp::Udiv, t8, seven64);
        let min_cap = self.b.binary(BinaryOp::Iadd, tdiv, one64);
        let cap_var = self.b.declare_var(Type::I64);
        let four64 = self.b.iconst(Type::I64, 4);
        self.b.def_var(cap_var, four64);
        let cap_hdr = self.b.create_block();
        let cap_body = self.b.create_block();
        let cap_done = self.b.create_block();
        self.b.jump(cap_hdr, &[]);
        self.b.switch_to_block(cap_hdr);
        let cur_cap = self.b.use_var(cap_var);
        let too_small = self.b.icmp(IntCC::Ult, cur_cap, min_cap);
        self.b.brif(too_small, cap_body, &[], cap_done, &[]);
        self.b.switch_to_block(cap_body);
        let dbl_cap = self.b.binary(BinaryOp::Ishl, cur_cap, one64);
        self.b.def_var(cap_var, dbl_cap);
        self.b.jump(cap_hdr, &[]);

        self.b.switch_to_block(cap_done);
        let new_n = self.b.use_var(cap_var);
        let (new_ctrl, new_mask, init_growth) = self.emit_alloc_raw_table(alloc_fn, new_n, hm.kv_size, hm.kv_align);
        let new_growth_var = self.b.declare_var(Type::I64);
        self.b.def_var(new_growth_var, init_growth);
        let copy_old_bb = self.b.create_block();
        let commit_grow_bb = self.b.create_block();
        self.b.brif(old_is_empty, commit_grow_bb, &[], copy_old_bb, &[]);

        self.b.switch_to_block(copy_old_bb);
        let oi_var = self.b.declare_var(Type::I64);
        self.b.def_var(oi_var, zero64);
        let rehash_hdr = self.b.create_block();
        let rehash_body = self.b.create_block();
        let rehash_move = self.b.create_block();
        let rehash_step = self.b.create_block();
        let rehash_free = self.b.create_block();
        self.b.jump(rehash_hdr, &[]);
        self.b.switch_to_block(rehash_hdr);
        let oi = self.b.use_var(oi_var);
        let more = self.b.icmp(IntCC::Ult, oi, old_n);
        self.b.brif(more, rehash_body, &[], rehash_free, &[]);
        self.b.switch_to_block(rehash_body);
        let oi_p = self.b.cast(CastOp::Bitcast, Type::Ptr, oi);
        let otag_ptr = self.b.binary(BinaryOp::Iadd, old_ctrl, oi_p);
        let otag = self.b.load(Type::I8, MemFlags::aligned(1), otag_ptr, 0);
        let zero8 = self.b.iconst(Type::I8, 0);
        let is_full = self.b.icmp(IntCC::Sge, otag, zero8);
        self.b.brif(is_full, rehash_move, &[], rehash_step, &[]);
        self.b.switch_to_block(rehash_move);
        let old_bptr = self.emit_bucket_ptr(old_ctrl, oi, hm.kv_size);
        let old_kptr = self.ptr_add(old_bptr, hm.k_off);
        let Some(eh) = self.emit_compute_hash(hb_addr, hm.s_ty, V::Scalar(old_kptr), k_ref_ty, expr)? else {
            return Ok(None);
        };
        let shift57 = self.b.iconst(Type::I64, 57);
        let eh2_64 = self.b.binary(BinaryOp::Ushr, eh, shift57);
        let eh2 = self.b.cast(CastOp::Trunc, Type::I8, eh2_64);
        let (new_idx, _) = self.emit_probe_empty_or_deleted(new_ctrl, new_mask, eh);
        self.emit_set_ctrl(new_ctrl, new_mask, new_idx, eh2);
        if hm.kv_size > 0 {
            let new_bptr = self.emit_bucket_ptr(new_ctrl, new_idx, hm.kv_size);
            let sz_v = self.b.iconst(Type::I64, hm.kv_size as u128);
            self.b.memcpy(new_bptr, old_bptr, sz_v);
        }
        let cur_ng = self.b.use_var(new_growth_var);
        let dec_ng = self.b.binary(BinaryOp::Isub, cur_ng, one64);
        self.b.def_var(new_growth_var, dec_ng);
        self.b.jump(rehash_step, &[]);
        self.b.switch_to_block(rehash_step);
        let cur_oi = self.b.use_var(oi_var);
        let next_oi = self.b.binary(BinaryOp::Iadd, cur_oi, one64);
        self.b.def_var(oi_var, next_oi);
        self.b.jump(rehash_hdr, &[]);
        self.b.switch_to_block(rehash_free);
        let table_align = hm.kv_align.max(16);
        let (old_ctrl_off, old_alloc_size) = self.emit_raw_table_sizes(old_n, hm.kv_size, table_align);
        let old_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, old_ctrl_off);
        let old_base = self.b.binary(BinaryOp::Isub, old_ctrl, old_off_p);
        let align_v = self.b.iconst(Type::I64, table_align as u128);
        self.b.call(dealloc_fn, &[old_base, old_alloc_size, align_v], &[]);
        self.b.jump(commit_grow_bb, &[]);

        self.b.switch_to_block(commit_grow_bb);
        let final_ng = self.b.use_var(new_growth_var);
        self.b.store(MemFlags::aligned(8), new_ctrl, map_ptr, hm.ctrl_off as i32);
        self.b.store(MemFlags::aligned(8), new_mask, map_ptr, hm.mask_off as i32);
        self.b.store(MemFlags::aligned(8), final_ng, map_ptr, hm.growth_off as i32);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        Ok(Some(()))
    }

    fn emit_raw_table_insert_vacant(
        &mut self,
        table_ptr: Value,
        vl: &HashMapVacantLayout,
        hash: Value,
        k_addr: Value,
        v_val: V,
    ) -> R<Value> {
        let one64 = self.b.iconst(Type::I64, 1);
        let cur_ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), table_ptr, vl.rt.ctrl_off as i32);
        let cur_mask = self.b.load(Type::I64, MemFlags::aligned(8), table_ptr, vl.rt.mask_off as i32);
        let (ins_idx, old_slot_tag) = self.emit_probe_empty_or_deleted(cur_ctrl, cur_mask, hash);
        let shift57 = self.b.iconst(Type::I64, 57);
        let h2_64 = self.b.binary(BinaryOp::Ushr, hash, shift57);
        let h2 = self.b.cast(CastOp::Trunc, Type::I8, h2_64);
        self.emit_set_ctrl(cur_ctrl, cur_mask, ins_idx, h2);
        let empty_tag = self.b.iconst(Type::I8, 0xff);
        let was_empty = self.b.icmp(IntCC::Eq, old_slot_tag, empty_tag);
        let cur_g = self.b.load(Type::I64, MemFlags::aligned(8), table_ptr, vl.rt.growth_off as i32);
        let dec_g = self.b.binary(BinaryOp::Isub, cur_g, one64);
        let next_g = self.b.select(was_empty, dec_g, cur_g);
        self.b.store(MemFlags::aligned(8), next_g, table_ptr, vl.rt.growth_off as i32);
        let ins_bptr = self.emit_bucket_ptr(cur_ctrl, ins_idx, vl.kv_size);
        let k_lay = self.lay(vl.k_ty)?;
        if k_lay.size > 0 {
            let dst_k = self.ptr_add(ins_bptr, vl.k_off);
            let ksz = self.b.iconst(Type::I64, k_lay.size as u128);
            self.b.memcpy(dst_k, k_addr, ksz);
        }
        let dst_v = self.ptr_add(ins_bptr, vl.v_off);
        self.store(Place::Mem(dst_v, None), v_val, vl.v_ty)?;
        let items = self.b.load(Type::I64, MemFlags::aligned(8), table_ptr, vl.rt.items_off as i32);
        let next_items = self.b.binary(BinaryOp::Iadd, items, one64);
        self.b.store(MemFlags::aligned(8), next_items, table_ptr, vl.rt.items_off as i32);
        Ok(dst_v)
    }

    fn emit_occupied_bucket_ptr(&mut self, occ_addr: Value, ol: &HashMapOccupiedLayout) -> Value {
        let raw_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), occ_addr, ol.elem_ptr_off as i32);
        if ol.kv_size == 0 {
            raw_ptr
        } else {
            let sz_p = self.b.iconst(Type::Ptr, ol.kv_size as u128);
            self.b.binary(BinaryOp::Isub, raw_ptr, sz_p)
        }
    }

    pub(super) fn try_lower_hashmap_clone(&mut self, ptr: Value, ty: Ty, clone_def: u32, expr: u32) -> R<Option<V>> {
        let Some(hm) = self.hash_map_layout(ty)? else {
            return Ok(None);
        };
        let Some(alloc_fn) = self.alloc_import("__rust_alloc") else {
            return Ok(None);
        };
        let lay = self.lay(ty)?;
        let out_slot = self.slot(lay.size.max(1), lay.align)?;
        let zero8 = self.b.iconst(Type::I8, 0);
        let sz_v = self.b.iconst(Type::I64, lay.size.max(1) as u128);
        self.b.memset(out_slot, zero8, sz_v);
        let src_hb = self.ptr_add(ptr, hm.hb_off);
        let cloned_hb = self.lower_clone_value(src_hb, hm.s_ty, clone_def, expr)?;
        if self.dead() {
            return Ok(Some(V::Zst));
        }
        let dst_hb = self.ptr_add(out_slot, hm.hb_off);
        self.store(Place::Mem(dst_hb, None), cloned_hb, hm.s_ty)?;

        let old_items = self.b.load(Type::I64, MemFlags::aligned(8), ptr, hm.items_off as i32);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let is_empty = self.b.icmp(IntCC::Eq, old_items, zero64);
        let empty_bb = self.b.create_block();
        let non_empty_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(is_empty, empty_bb, &[], non_empty_bb, &[]);

        self.b.switch_to_block(empty_bb);
        let empty_ctrl = self.emit_empty_ctrl_ptr();
        self.b.store(MemFlags::aligned(8), empty_ctrl, out_slot, hm.ctrl_off as i32);
        self.b.store(MemFlags::aligned(8), zero64, out_slot, hm.mask_off as i32);
        self.b.store(MemFlags::aligned(8), zero64, out_slot, hm.growth_off as i32);
        self.b.store(MemFlags::aligned(8), zero64, out_slot, hm.items_off as i32);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(non_empty_bb);
        let old_ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), ptr, hm.ctrl_off as i32);
        let old_mask = self.b.load(Type::I64, MemFlags::aligned(8), ptr, hm.mask_off as i32);
        let old_growth = self.b.load(Type::I64, MemFlags::aligned(8), ptr, hm.growth_off as i32);
        let old_n = self.b.binary(BinaryOp::Iadd, old_mask, one64);
        let (new_ctrl, new_mask, _) = self.emit_alloc_raw_table(alloc_fn, old_n, hm.kv_size, hm.kv_align);
        let sixteen = self.b.iconst(Type::I64, 16);
        let ctrl_bytes = self.b.binary(BinaryOp::Iadd, old_n, sixteen);
        self.b.memcpy(new_ctrl, old_ctrl, ctrl_bytes);
        let idx_var = self.b.declare_var(Type::I64);
        self.b.def_var(idx_var, zero64);

        let hdr = self.b.create_block();
        let body = self.b.create_block();
        let copy_bb = self.b.create_block();
        let step = self.b.create_block();
        let commit_bb = self.b.create_block();
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(hdr);
        let i = self.b.use_var(idx_var);
        let more = self.b.icmp(IntCC::Ult, i, old_n);
        self.b.brif(more, body, &[], commit_bb, &[]);
        self.b.switch_to_block(body);
        let i_p = self.b.cast(CastOp::Bitcast, Type::Ptr, i);
        let tp = self.b.binary(BinaryOp::Iadd, old_ctrl, i_p);
        let tag = self.b.load(Type::I8, MemFlags::aligned(1), tp, 0);
        let is_full = self.b.icmp(IntCC::Sge, tag, zero8);
        self.b.brif(is_full, copy_bb, &[], step, &[]);
        self.b.switch_to_block(copy_bb);
        let old_bp = self.emit_bucket_ptr(old_ctrl, i, hm.kv_size);
        let old_kp = self.ptr_add(old_bp, hm.k_off);
        let old_vp = self.ptr_add(old_bp, hm.v_off);
        let ck = self.lower_clone_value(old_kp, hm.k_ty, clone_def, expr)?;
        let cv = self.lower_clone_value(old_vp, hm.v_ty, clone_def, expr)?;
        let new_bp = self.emit_bucket_ptr(new_ctrl, i, hm.kv_size);
        let dst_k = self.ptr_add(new_bp, hm.k_off);
        self.store(Place::Mem(dst_k, None), ck, hm.k_ty)?;
        let dst_v = self.ptr_add(new_bp, hm.v_off);
        self.store(Place::Mem(dst_v, None), cv, hm.v_ty)?;
        self.b.jump(step, &[]);

        self.b.switch_to_block(step);
        let cur_i = self.b.use_var(idx_var);
        let next_i = self.b.binary(BinaryOp::Iadd, cur_i, one64);
        self.b.def_var(idx_var, next_i);
        self.b.jump(hdr, &[]);

        self.b.switch_to_block(commit_bb);
        self.b.store(MemFlags::aligned(8), new_ctrl, out_slot, hm.ctrl_off as i32);
        self.b.store(MemFlags::aligned(8), new_mask, out_slot, hm.mask_off as i32);
        self.b.store(MemFlags::aligned(8), old_growth, out_slot, hm.growth_off as i32);
        self.b.store(MemFlags::aligned(8), old_items, out_slot, hm.items_off as i32);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        self.canonical_owned(out_slot, ty).map(Some)
    }

    pub(super) fn try_lower_hashmap_eq(&mut self, lval: V, lty: Ty, rval: V, rty: Ty, negate: bool, expr: u32) -> R<Option<V>> {
        let li = self.world.tys.inner(lty);
        let ri = self.world.tys.inner(rty);
        if li != ri {
            return Ok(None);
        }
        let Some(hm) = self.hash_map_layout(li)? else {
            return Ok(None);
        };
        let k_ref_ty = self.world.tys.reference(hm.k_ty, false);
        if !self.can_compute_hash_ty(hm.s_ty, hm.k_ty)? || !self.can_borrow_eq(hm.k_ty, k_ref_ty) {
            return Ok(None);
        }
        let lp = self.scalar(lval, lty)?;
        let rp = self.scalar(rval, rty)?;
        let l_items = self.b.load(Type::I64, MemFlags::aligned(8), lp, hm.items_off as i32);
        let r_items = self.b.load(Type::I64, MemFlags::aligned(8), rp, hm.items_off as i32);
        let same_len = self.b.icmp(IntCC::Eq, l_items, r_items);
        let res_var = self.b.declare_var(Type::I8);
        let f_v = self.b.iconst(Type::I8, if negate { 1 } else { 0 });
        let t_v = self.b.iconst(Type::I8, if negate { 0 } else { 1 });
        self.b.def_var(res_var, f_v);

        let check_empty_bb = self.b.create_block();
        let loop_init_bb = self.b.create_block();
        let hdr = self.b.create_block();
        let body = self.b.create_block();
        let probe_bb = self.b.create_block();
        let val_cmp_bb = self.b.create_block();
        let step = self.b.create_block();
        let eq_bb = self.b.create_block();
        let done_bb = self.b.create_block();

        self.b.brif(same_len, check_empty_bb, &[], done_bb, &[]);
        self.b.switch_to_block(check_empty_bb);
        let zero64 = self.b.iconst(Type::I64, 0);
        let is_empty = self.b.icmp(IntCC::Eq, l_items, zero64);
        self.b.brif(is_empty, eq_bb, &[], loop_init_bb, &[]);

        self.b.switch_to_block(loop_init_bb);
        let one64 = self.b.iconst(Type::I64, 1);
        let l_ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), lp, hm.ctrl_off as i32);
        let l_mask = self.b.load(Type::I64, MemFlags::aligned(8), lp, hm.mask_off as i32);
        let l_n = self.b.binary(BinaryOp::Iadd, l_mask, one64);
        let r_ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), rp, hm.ctrl_off as i32);
        let r_mask = self.b.load(Type::I64, MemFlags::aligned(8), rp, hm.mask_off as i32);
        let r_hb = self.ptr_add(rp, hm.hb_off);
        let idx_var = self.b.declare_var(Type::I64);
        self.b.def_var(idx_var, zero64);
        self.b.jump(hdr, &[]);

        self.b.switch_to_block(hdr);
        let i = self.b.use_var(idx_var);
        let more = self.b.icmp(IntCC::Ult, i, l_n);
        self.b.brif(more, body, &[], eq_bb, &[]);

        self.b.switch_to_block(body);
        let i_p = self.b.cast(CastOp::Bitcast, Type::Ptr, i);
        let tp = self.b.binary(BinaryOp::Iadd, l_ctrl, i_p);
        let tag = self.b.load(Type::I8, MemFlags::aligned(1), tp, 0);
        let zero8 = self.b.iconst(Type::I8, 0);
        let is_full = self.b.icmp(IntCC::Sge, tag, zero8);
        self.b.brif(is_full, probe_bb, &[], step, &[]);

        self.b.switch_to_block(probe_bb);
        let l_bp = self.emit_bucket_ptr(l_ctrl, i, hm.kv_size);
        let l_kp = self.ptr_add(l_bp, hm.k_off);
        let k_ref_ty = self.world.tys.reference(hm.k_ty, false);
        let Some(hash) = self.emit_compute_hash(r_hb, hm.s_ty, V::Scalar(l_kp), k_ref_ty, expr)? else {
            return Ok(None);
        };
        let Some((found, _, r_bp)) = self.emit_probe_find(r_ctrl, r_mask, hash, &hm, V::Scalar(l_kp), k_ref_ty, expr)? else {
            return Ok(None);
        };
        self.b.brif(found, val_cmp_bb, &[], done_bb, &[]);

        self.b.switch_to_block(val_cmp_bb);
        let l_vp = self.ptr_add(l_bp, hm.v_off);
        let r_vp = self.ptr_add(r_bp, hm.v_off);
        let v_ref_ty = self.world.tys.reference(hm.v_ty, false);
        let veq = if let Some(v) = self.try_inline_eq((V::Scalar(l_vp), v_ref_ty), (V::Scalar(r_vp), v_ref_ty), false, expr)? {
            self.scalar(v, Tys::BOOL)?
        } else if let Some(peq) = self.world.lang_def("eq")
            && let Some(eq_m) = self.world.trait_method(peq, "eq")
        {
            let margs = self.world.tys.tuple(&[hm.v_ty, hm.v_ty]);
            let abi = self.abi_for(eq_m, margs, expr)?;
            let r = self.call_args(&abi, &[(V::Scalar(l_vp), v_ref_ty), (V::Scalar(r_vp), v_ref_ty)], Tys::BOOL)?;
            self.scalar(r, Tys::BOOL)?
        } else {
            return Ok(None);
        };
        self.b.brif(veq, step, &[], done_bb, &[]);

        self.b.switch_to_block(step);
        let cur_i = self.b.use_var(idx_var);
        let next_i = self.b.binary(BinaryOp::Iadd, cur_i, one64);
        self.b.def_var(idx_var, next_i);
        self.b.jump(hdr, &[]);

        self.b.switch_to_block(eq_bb);
        self.b.def_var(res_var, t_v);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        Ok(Some(V::Scalar(self.b.use_var(res_var))))
    }

    pub(super) fn try_lower_hashmap_debug_fmt(
        &mut self,
        (recv_val, recv_ty): (V, Ty),
        (fmt_val, fmt_ty): (V, Ty),
        ret_ty: Ty,
        depth: u8,
        expr: u32,
    ) -> R<Option<V>> {
        let self_ty = self.world.tys.inner(recv_ty);
        let Some(hm) = self.hash_map_layout(self_ty)? else {
            return Ok(None);
        };
        let res_def = self.world.tys.a(ret_ty);
        let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
            return Ok(None);
        };
        let fmt_inner = self.world.tys.inner(fmt_ty);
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
        let write_str_abi = self.abi_for(write_str_def, write_str_args, expr)?;
        let map_ptr = self.scalar(recv_val, recv_ty)?;
        let dest = self.dest(ret_ty)?;
        let join = self.b.create_block();

        let r_open = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, "{", ret_ty)?;
        let open_p = self.spill(r_open, ret_ty)?;
        let err_open = self.b.create_block();
        let check_nonempty = self.b.create_block();
        if let Some(cond) = self.variant_test(open_p, ret_ty, err_v)? {
            self.b.brif(cond, err_open, &[], check_nonempty, &[]);
        } else {
            self.b.jump(check_nonempty, &[]);
        }
        self.b.switch_to_block(err_open);
        if let Some(d) = dest {
            let ev = self.read(open_p, ret_ty)?;
            self.store(d, ev, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(check_nonempty);
        let items = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.items_off as i32);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let has_items = self.b.icmp(IntCC::Ne, items, zero64);
        let loop_init = self.b.create_block();
        let close_bb = self.b.create_block();
        self.b.brif(has_items, loop_init, &[], close_bb, &[]);

        self.b.switch_to_block(loop_init);
        let ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, hm.ctrl_off as i32);
        let mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.mask_off as i32);
        let n = self.b.binary(BinaryOp::Iadd, mask, one64);
        let idx_var = self.b.declare_var(Type::I64);
        let first_var = self.b.declare_var(Type::I8);
        self.b.def_var(idx_var, zero64);
        let one8 = self.b.iconst(Type::I8, 1);
        self.b.def_var(first_var, one8);
        let hdr = self.b.create_block();
        let body = self.b.create_block();
        let emit_bb = self.b.create_block();
        let sep_bb = self.b.create_block();
        let kv_bb = self.b.create_block();
        let step_bb = self.b.create_block();
        self.b.jump(hdr, &[]);

        self.b.switch_to_block(hdr);
        let i = self.b.use_var(idx_var);
        let more = self.b.icmp(IntCC::Ult, i, n);
        self.b.brif(more, body, &[], close_bb, &[]);

        self.b.switch_to_block(body);
        let i_p = self.b.cast(CastOp::Bitcast, Type::Ptr, i);
        let tp = self.b.binary(BinaryOp::Iadd, ctrl, i_p);
        let tag = self.b.load(Type::I8, MemFlags::aligned(1), tp, 0);
        let zero8 = self.b.iconst(Type::I8, 0);
        let is_full = self.b.icmp(IntCC::Sge, tag, zero8);
        self.b.brif(is_full, emit_bb, &[], step_bb, &[]);

        self.b.switch_to_block(emit_bb);
        let is_first = self.b.use_var(first_var);
        let f_zero = self.b.iconst(Type::I8, 0);
        let need_sep = self.b.icmp(IntCC::Eq, is_first, f_zero);
        self.b.def_var(first_var, f_zero);
        self.b.brif(need_sep, sep_bb, &[], kv_bb, &[]);

        self.b.switch_to_block(sep_bb);
        let r_sep = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, ", ", ret_ty)?;
        let sep_p = self.spill(r_sep, ret_ty)?;
        let err_sep = self.b.create_block();
        if let Some(cond) = self.variant_test(sep_p, ret_ty, err_v)? {
            self.b.brif(cond, err_sep, &[], kv_bb, &[]);
        } else {
            self.b.jump(kv_bb, &[]);
        }
        self.b.switch_to_block(err_sep);
        if let Some(d) = dest {
            let ev = self.read(sep_p, ret_ty)?;
            self.store(d, ev, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(kv_bb);
        let bp = self.emit_bucket_ptr(ctrl, i, hm.kv_size);
        let kp = self.ptr_add(bp, hm.k_off);
        let k_ref_ty = self.world.tys.reference(hm.k_ty, false);
        let r_k = if let Some(inlined) = self.try_lower_debug_fmt((V::Scalar(kp), k_ref_ty), (fmt_val, fmt_ty), ret_ty, depth + 1, expr)? {
            inlined
        } else {
            let dargs = self.world.tys.tuple(&[hm.k_ty]);
            let dabi = self.abi_for(debug_fmt_def, dargs, expr)?;
            self.call_args(&dabi, &[(V::Scalar(kp), k_ref_ty), (fmt_val, fmt_ty)], ret_ty)?
        };
        let kp_res = self.spill(r_k, ret_ty)?;
        let err_k = self.b.create_block();
        let colon_bb = self.b.create_block();
        if let Some(cond) = self.variant_test(kp_res, ret_ty, err_v)? {
            self.b.brif(cond, err_k, &[], colon_bb, &[]);
        } else {
            self.b.jump(colon_bb, &[]);
        }
        self.b.switch_to_block(err_k);
        if let Some(d) = dest {
            let ev = self.read(kp_res, ret_ty)?;
            self.store(d, ev, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(colon_bb);
        let r_col = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, ": ", ret_ty)?;
        let col_p = self.spill(r_col, ret_ty)?;
        let err_col = self.b.create_block();
        let val_bb = self.b.create_block();
        if let Some(cond) = self.variant_test(col_p, ret_ty, err_v)? {
            self.b.brif(cond, err_col, &[], val_bb, &[]);
        } else {
            self.b.jump(val_bb, &[]);
        }
        self.b.switch_to_block(err_col);
        if let Some(d) = dest {
            let ev = self.read(col_p, ret_ty)?;
            self.store(d, ev, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(val_bb);
        let vp = self.ptr_add(bp, hm.v_off);
        let v_ref_ty = self.world.tys.reference(hm.v_ty, false);
        let r_v = if let Some(inlined) = self.try_lower_debug_fmt((V::Scalar(vp), v_ref_ty), (fmt_val, fmt_ty), ret_ty, depth + 1, expr)? {
            inlined
        } else {
            let dargs = self.world.tys.tuple(&[hm.v_ty]);
            let dabi = self.abi_for(debug_fmt_def, dargs, expr)?;
            self.call_args(&dabi, &[(V::Scalar(vp), v_ref_ty), (fmt_val, fmt_ty)], ret_ty)?
        };
        let vp_res = self.spill(r_v, ret_ty)?;
        let err_val = self.b.create_block();
        if let Some(cond) = self.variant_test(vp_res, ret_ty, err_v)? {
            self.b.brif(cond, err_val, &[], step_bb, &[]);
        } else {
            self.b.jump(step_bb, &[]);
        }
        self.b.switch_to_block(err_val);
        if let Some(d) = dest {
            let ev = self.read(vp_res, ret_ty)?;
            self.store(d, ev, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(step_bb);
        let cur_i = self.b.use_var(idx_var);
        let next_i = self.b.binary(BinaryOp::Iadd, cur_i, one64);
        self.b.def_var(idx_var, next_i);
        self.b.jump(hdr, &[]);

        self.b.switch_to_block(close_bb);
        let r_close = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, "}", ret_ty)?;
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

    fn call_ext_method(&mut self, recv_ty: Ty, name: &str, args: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let methods = self.world.ext_methods(recv_ty, name, true);
        let Some(&(mdef, _)) = methods.first() else {
            return Ok(None);
        };
        let abi = self.abi_for(mdef, Tys::UNIT, expr)?;
        let out = self.call_args(&abi, args, ret_ty)?;
        Ok(Some(out))
    }

    fn emit_panicking_flag(&mut self, expr: u32) -> R<Value> {
        if let Some(def) = self.world.path_def("std::panicking::panic_count::get_count")
            && let Ok(abi) = self.abi_for(def, Tys::UNIT, expr)
            && abi.sig.params.is_empty()
            && abi.sig.returns.len() == 1
        {
            let ret_t = abi.sig.returns[0].ty;
            let cs = self.b.call(abi.func, &[], &[ret_t])[0];
            let zero = self.b.iconst(ret_t, 0);
            return Ok(self.b.icmp(IntCC::Ne, cs, zero));
        }
        Ok(self.b.iconst(Type::I8, 0))
    }

    fn wrap_lock_result(&mut self, guard_val: V, guard_ty: Ty, poisoned: Value, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Result", true) != Some(self.world.tys.a(ret_ty)) {
            return Ok(None);
        }
        let res_def = self.world.tys.a(ret_ty);
        let res_args = self.world.tys.args_of(ret_ty);
        if res_args.len() != 2 || res_args[0] != guard_ty {
            return Ok(None);
        }
        let err_ty = res_args[1];
        if self.world.tys.kind(err_ty) != K::Adt || self.world.path(self.world.tys.a(err_ty)) != "std::sync::poison::PoisonError" {
            return Ok(None);
        }
        let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
            return Ok(None);
        };
        let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
            return Ok(None);
        };
        let dest = self.dest(ret_ty)?;
        let zero8 = self.b.iconst(Type::I8, 0);
        let is_poisoned = self.b.icmp(IntCC::Ne, poisoned, zero8);
        let ok_bb = self.b.create_block();
        let err_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(is_poisoned, err_bb, &[], ok_bb, &[]);
        self.b.switch_to_block(ok_bb);
        let ok_res = self.construct(ret_ty, ok_v, &[guard_val])?;
        if let Some(d) = dest {
            self.store(d, ok_res, ret_ty)?;
        }
        self.b.jump(done_bb, &[]);
        self.b.switch_to_block(err_bb);
        self.b.set_cold(err_bb);
        let perr = self.construct(err_ty, 0, &[guard_val])?;
        let err_res = self.construct(ret_ty, err_v, &[perr])?;
        if let Some(d) = dest {
            self.store(d, err_res, ret_ty)?;
        }
        self.b.jump(done_bb, &[]);
        self.b.switch_to_block(done_bb);
        let _ = expr;
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    pub(super) fn try_inline_sync_guard_deref(&mut self, addr: Value, cur_ty: Ty, target: Ty) -> R<Option<V>> {
        if self.world.tys.kind(cur_ty) != K::Adt {
            return Ok(None);
        }
        if matches!(self.world.tys.kind(target), K::Slice | K::Str | K::Dyn) {
            return Ok(None);
        }
        let adt = self.world.tys.a(cur_ty);
        let p = self.world.path(adt);
        if p == "std::sync::poison::rwlock::RwLockReadGuard" {
            let Some((data_off, _)) = self.field_offset_by_name(cur_ty, "data")? else {
                return Ok(None);
            };
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, data_off as i32);
            return Ok(Some(V::Scalar(ptr)));
        }
        if p == "std::sync::poison::rwlock::RwLockWriteGuard" {
            let Some((lock_off, lock_ref_ty)) = self.field_offset_by_name(cur_ty, "lock")? else {
                return Ok(None);
            };
            if !self.world.tys.kind(lock_ref_ty).is_ref() {
                return Ok(None);
            }
            let rwlock_ty = self.world.tys.inner(lock_ref_ty);
            let Some(rw) = self.rwlock_offsets(rwlock_ty)? else {
                return Ok(None);
            };
            let lock_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, lock_off as i32);
            return Ok(Some(V::Scalar(self.ptr_add(lock_ptr, rw.data_off))));
        }
        if p == "std::sync::poison::mutex::MutexGuard" {
            let Some((lock_off, lock_ref_ty)) = self.field_offset_by_name(cur_ty, "lock")? else {
                return Ok(None);
            };
            if !self.world.tys.kind(lock_ref_ty).is_ref() {
                return Ok(None);
            }
            let mutex_ty = self.world.tys.inner(lock_ref_ty);
            let Some(mx) = self.mutex_offsets(mutex_ty)? else {
                return Ok(None);
            };
            let lock_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, lock_off as i32);
            return Ok(Some(V::Scalar(self.ptr_add(lock_ptr, mx.data_off))));
        }
        Ok(None)
    }

    pub(super) fn try_inline_partial_ord(&mut self, lhs: (V, Ty), rhs: (V, Ty), op: &str, expr: u32) -> R<Option<V>> {
        let (int_cc, flt_cc) = match op {
            "<" | "lt" => (IntCC::Slt, FloatCC::Olt),
            "<=" | "le" => (IntCC::Sle, FloatCC::Ole),
            ">" | "gt" => (IntCC::Sgt, FloatCC::Ogt),
            ">=" | "ge" => (IntCC::Sge, FloatCC::Oge),
            _ => return Ok(None),
        };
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
        if li == ri && matches!(self.world.tys.kind(li), K::F32 | K::F64) {
            let lp = self.scalar(lval, lty)?;
            let rp = self.scalar(rval, rty)?;
            let lv = self.read(Place::Mem(lp, None), li)?;
            let rv = self.read(Place::Mem(rp, None), ri)?;
            let ls = self.scalar(lv, li)?;
            let rs = self.scalar(rv, ri)?;
            return Ok(Some(V::Scalar(self.b.fcmp(flt_cc, ls, rs))));
        }
        let Some(ord_def) = self.world.path_def("core::cmp::Ordering") else {
            return Ok(None);
        };
        let ord_ty = self.world.tys.adt(ord_def, &[]);
        let Some(equal_v) = self.adt_variant_by_name(ord_def, "Equal") else {
            return Ok(None);
        };
        let ord_val = if let Some(v) = self.try_inline_cmp((lval, lty), (rval, rty), ord_ty, expr)? {
            Some(v)
        } else if li == ri
            && !matches!(self.world.tys.kind(li), K::Str | K::Slice | K::Dyn)
            && let Some(ord_trait) = self.world.path_def("core::cmp::Ord")
            && let Some(cmp_def) = self.world.trait_method(ord_trait, "cmp")
            && let Some((impl_fn, rlist)) = self.world.resolve_trait_call(cmp_def, &[li])
            && {
                let rargs = self.world.tys.tuple(&rlist);
                !self.world.ext.def_src.contains_key(&impl_fn) || self.world.ext_mono(impl_fn, rargs).is_some()
            }
        {
            let rargs = self.world.tys.tuple(&rlist);
            let ref_ty = self.world.tys.reference(li, false);
            let abi = self.abi_for(impl_fn, rargs, expr)?;
            Some(self.call_args(&abi, &[(lval, ref_ty), (rval, ref_ty)], ord_ty)?)
        } else {
            None
        };
        if let Some(ord_val) = ord_val {
            let ord_s = self.scalar(ord_val, ord_ty)?;
            let eq_v = self.construct(ord_ty, equal_v, &[])?;
            let eq_s = self.scalar(eq_v, ord_ty)?;
            return Ok(Some(V::Scalar(self.b.icmp(int_cc, ord_s, eq_s))));
        }
        if !matches!(self.world.tys.kind(li), K::Str | K::Slice | K::Dyn)
            && !matches!(self.world.tys.kind(ri), K::Str | K::Slice | K::Dyn)
            && let Some(pord_trait) = self.world.path_def("core::cmp::PartialOrd")
            && let Some(pcmp_def) = self.world.trait_method(pord_trait, "partial_cmp")
            && let Some((impl_fn, rlist)) = self.world.resolve_trait_call(pcmp_def, &[li, ri])
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
        {
            let rargs = self.world.tys.tuple(&rlist);
            if !self.world.ext.def_src.contains_key(&impl_fn) || self.world.ext_mono(impl_fn, rargs).is_some() {
                let lref = self.world.tys.reference(li, false);
                let rref = self.world.tys.reference(ri, false);
                let opt_ord_ty = self.world.tys.adt(opt_def, &[ord_ty]);
                let abi = self.abi_for(impl_fn, rargs, expr)?;
                let opt_val = self.call_args(&abi, &[(lval, lref), (rval, rref)], opt_ord_ty)?;
                let opt_p = self.spill(opt_val, opt_ord_ty)?;
                if let Some(is_some) = self.variant_test(opt_p, opt_ord_ty, some_v)? {
                    let res_var = self.b.declare_var(Type::I8);
                    let fval = self.b.iconst(Type::I8, 0);
                    self.b.def_var(res_var, fval);
                    let some_bb = self.b.create_block();
                    let join = self.b.create_block();
                    self.b.brif(is_some, some_bb, &[], join, &[]);
                    self.b.switch_to_block(some_bb);
                    let ord_p = self.project_field_any(opt_p, opt_ord_ty, some_v, 0, expr)?;
                    let ov = self.read(ord_p, ord_ty)?;
                    let os = self.scalar(ov, ord_ty)?;
                    let eq_v = self.construct(ord_ty, equal_v, &[])?;
                    let eq_s = self.scalar(eq_v, ord_ty)?;
                    let cmp_b = self.b.icmp(int_cc, os, eq_s);
                    self.b.def_var(res_var, cmp_b);
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(join);
                    return Ok(Some(V::Scalar(self.b.use_var(res_var))));
                }
            }
        }
        Ok(None)
    }

    pub(super) fn try_drop_sync_or_map(&mut self, addr: Value, ty: Ty, def: u32, state: &mut DropState) -> R<bool> {
        let p = self.world.path(def);
        if p == "std::sync::poison::rwlock::RwLock" {
            let Some(rw) = self.rwlock_offsets(ty)? else {
                return Ok(false);
            };
            if self.needs_drop(rw.data_ty)? {
                let data_ptr = self.ptr_add(addr, rw.data_off);
                state.depth += 1;
                self.drop_glue_depth(data_ptr, rw.data_ty, state)?;
                state.depth -= 1;
            }
            return Ok(true);
        }
        if p == "std::sync::poison::mutex::Mutex" {
            let Some(mx) = self.mutex_offsets(ty)? else {
                return Ok(false);
            };
            if self.needs_drop(mx.data_ty)? {
                let data_ptr = self.ptr_add(addr, mx.data_off);
                state.depth += 1;
                self.drop_glue_depth(data_ptr, mx.data_ty, state)?;
                state.depth -= 1;
            }
            return Ok(true);
        }
        if p == "std::sync::poison::rwlock::RwLockReadGuard" {
            let Some((inner_lock_off, inner_ref_ty)) = self.field_offset_by_name(ty, "inner_lock")? else {
                return Ok(false);
            };
            if !self.world.tys.kind(inner_ref_ty).is_ref() {
                return Ok(false);
            }
            let futex_ty = self.world.tys.inner(inner_ref_ty);
            let Some((state_off, _)) = self.field_offset_by_name(futex_ty, "state")? else {
                return Ok(false);
            };
            let wake_methods = self.world.ext_methods(futex_ty, "wake_writer_or_readers", true);
            let Some(&(wake_def, _)) = wake_methods.first() else {
                return Ok(false);
            };
            let wake_abi = self.abi_for(wake_def, Tys::UNIT, 0)?;
            let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, inner_lock_off as i32);
            let state_ptr = self.ptr_add(inner_ptr, state_off);
            let one32 = self.b.iconst(Type::I32, 1);
            let old = self.b.atomic_rmw(RmwOp::Sub, AtomicOrdering::Release, state_ptr, one32);
            let new_state = self.b.binary(BinaryOp::Isub, old, one32);
            let readers_mask = self.b.iconst(Type::I32, 0x3fff_ffff);
            let zero32 = self.b.iconst(Type::I32, 0);
            let readers = self.b.binary(BinaryOp::Band, new_state, readers_mask);
            let no_readers = self.b.icmp(IntCC::Eq, readers, zero32);
            let has_waiters = self.b.icmp(IntCC::Ne, new_state, zero32);
            let should_wake = self.b.binary(BinaryOp::Band, no_readers, has_waiters);
            let wake_bb = self.b.create_block();
            let done_bb = self.b.create_block();
            self.b.brif(should_wake, wake_bb, &[], done_bb, &[]);
            self.b.switch_to_block(wake_bb);
            self.b.set_cold(wake_bb);
            if wake_abi.sig.params.len() == 2 && wake_abi.sig.returns.is_empty() {
                let _ = self.b.call(wake_abi.func, &[inner_ptr, new_state], &[]);
            }
            self.b.jump(done_bb, &[]);
            self.b.switch_to_block(done_bb);
            return Ok(true);
        }
        if p == "std::sync::poison::rwlock::RwLockWriteGuard" {
            let Some((lock_off, lock_ref_ty)) = self.field_offset_by_name(ty, "lock")? else {
                return Ok(false);
            };
            let Some((poison_off, _)) = self.field_offset_by_name(ty, "poison")? else {
                return Ok(false);
            };
            if !self.world.tys.kind(lock_ref_ty).is_ref() {
                return Ok(false);
            }
            let rwlock_ty = self.world.tys.inner(lock_ref_ty);
            let Some(rw) = self.rwlock_offsets(rwlock_ty)? else {
                return Ok(false);
            };
            let wake_methods = self.world.ext_methods(rw.futex_ty, "wake_writer_or_readers", true);
            let Some(&(wake_def, _)) = wake_methods.first() else {
                return Ok(false);
            };
            let wake_abi = self.abi_for(wake_def, Tys::UNIT, 0)?;
            let lock_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, lock_off as i32);
            let was_panicking = self.b.load(Type::I8, MemFlags::aligned(1), addr, poison_off as i32);
            let zero8 = self.b.iconst(Type::I8, 0);
            let not_prev_panic = self.b.icmp(IntCC::Eq, was_panicking, zero8);
            let check_panic_bb = self.b.create_block();
            let set_poison_bb = self.b.create_block();
            let unlock_bb = self.b.create_block();
            self.b.brif(not_prev_panic, check_panic_bb, &[], unlock_bb, &[]);
            self.b.switch_to_block(check_panic_bb);
            let now_panic = self.emit_panicking_flag(0)?;
            self.b.brif(now_panic, set_poison_bb, &[], unlock_bb, &[]);
            self.b.switch_to_block(set_poison_bb);
            self.b.set_cold(set_poison_bb);
            let one8 = self.b.iconst(Type::I8, 1);
            let poison_ptr = self.ptr_add(lock_ptr, rw.poison_off);
            self.b.atomic_store(AtomicOrdering::Relaxed, one8, poison_ptr);
            self.b.jump(unlock_bb, &[]);
            self.b.switch_to_block(unlock_bb);
            let inner_ptr = self.ptr_add(lock_ptr, rw.inner_off);
            let state_ptr = self.ptr_add(inner_ptr, rw.state_off);
            let write_locked = self.b.iconst(Type::I32, 0x3fff_ffff);
            let old = self.b.atomic_rmw(RmwOp::Sub, AtomicOrdering::Release, state_ptr, write_locked);
            let new_state = self.b.binary(BinaryOp::Isub, old, write_locked);
            let waiters_mask = self.b.iconst(Type::I32, 0xc000_0000);
            let zero32 = self.b.iconst(Type::I32, 0);
            let waiters = self.b.binary(BinaryOp::Band, new_state, waiters_mask);
            let should_wake = self.b.icmp(IntCC::Ne, waiters, zero32);
            let wake_bb = self.b.create_block();
            let done_bb = self.b.create_block();
            self.b.brif(should_wake, wake_bb, &[], done_bb, &[]);
            self.b.switch_to_block(wake_bb);
            self.b.set_cold(wake_bb);
            if wake_abi.sig.params.len() == 2 && wake_abi.sig.returns.is_empty() {
                let _ = self.b.call(wake_abi.func, &[inner_ptr, new_state], &[]);
            }
            self.b.jump(done_bb, &[]);
            self.b.switch_to_block(done_bb);
            return Ok(true);
        }
        if p == "std::sync::poison::mutex::MutexGuard" {
            let Some((lock_off, lock_ref_ty)) = self.field_offset_by_name(ty, "lock")? else {
                return Ok(false);
            };
            let Some((poison_off, _)) = self.field_offset_by_name(ty, "poison")? else {
                return Ok(false);
            };
            if !self.world.tys.kind(lock_ref_ty).is_ref() {
                return Ok(false);
            }
            let mutex_ty = self.world.tys.inner(lock_ref_ty);
            let Some(mx) = self.mutex_offsets(mutex_ty)? else {
                return Ok(false);
            };
            let wake_methods = self.world.ext_methods(mx.futex_ty, "wake", true);
            let Some(&(wake_def, _)) = wake_methods.first() else {
                return Ok(false);
            };
            let wake_abi = self.abi_for(wake_def, Tys::UNIT, 0)?;
            let lock_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, lock_off as i32);
            let was_panicking = self.b.load(Type::I8, MemFlags::aligned(1), addr, poison_off as i32);
            let zero8 = self.b.iconst(Type::I8, 0);
            let not_prev_panic = self.b.icmp(IntCC::Eq, was_panicking, zero8);
            let check_panic_bb = self.b.create_block();
            let set_poison_bb = self.b.create_block();
            let unlock_bb = self.b.create_block();
            self.b.brif(not_prev_panic, check_panic_bb, &[], unlock_bb, &[]);
            self.b.switch_to_block(check_panic_bb);
            let now_panic = self.emit_panicking_flag(0)?;
            self.b.brif(now_panic, set_poison_bb, &[], unlock_bb, &[]);
            self.b.switch_to_block(set_poison_bb);
            self.b.set_cold(set_poison_bb);
            let one8 = self.b.iconst(Type::I8, 1);
            let poison_ptr = self.ptr_add(lock_ptr, mx.poison_off);
            self.b.atomic_store(AtomicOrdering::Relaxed, one8, poison_ptr);
            self.b.jump(unlock_bb, &[]);
            self.b.switch_to_block(unlock_bb);
            let inner_ptr = self.ptr_add(lock_ptr, mx.inner_off);
            let futex_ptr = self.ptr_add(inner_ptr, mx.futex_field_off);
            let zero32 = self.b.iconst(Type::I32, 0);
            let two32 = self.b.iconst(Type::I32, 2);
            let old = self.b.atomic_rmw(RmwOp::Xchg, AtomicOrdering::Release, futex_ptr, zero32);
            let contended = self.b.icmp(IntCC::Eq, old, two32);
            let wake_bb = self.b.create_block();
            let done_bb = self.b.create_block();
            self.b.brif(contended, wake_bb, &[], done_bb, &[]);
            self.b.switch_to_block(wake_bb);
            self.b.set_cold(wake_bb);
            if wake_abi.sig.params.len() == 1 && wake_abi.sig.returns.is_empty() {
                let _ = self.b.call(wake_abi.func, &[inner_ptr], &[]);
            }
            self.b.jump(done_bb, &[]);
            self.b.switch_to_block(done_bb);
            return Ok(true);
        }
        if p == "hashbrown::raw::RawTable" {
            let Some(rt) = self.raw_table_layout(ty)? else {
                return Ok(false);
            };
            let Some(dealloc_fn) = self.alloc_import("__rust_dealloc") else {
                return Ok(false);
            };
            let elem_lay = self.lay(rt.elem_ty)?;
            let elem_size = elem_lay.size;
            let table_align = (elem_lay.align.max(1) as u64).max(16);
            let mask = self.b.load(Type::I64, MemFlags::aligned(8), addr, rt.mask_off as i32);
            let zero = self.b.iconst(Type::I64, 0);
            let has_alloc = self.b.icmp(IntCC::Ne, mask, zero);
            let free_bb = self.b.create_block();
            let done_bb = self.b.create_block();
            self.b.brif(has_alloc, free_bb, &[], done_bb, &[]);
            self.b.switch_to_block(free_bb);
            let ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, rt.ctrl_off as i32);
            let one = self.b.iconst(Type::I64, 1);
            let n = self.b.binary(BinaryOp::Iadd, mask, one);
            if self.needs_drop(rt.elem_ty)? {
                let idx_var = self.b.declare_var(Type::I64);
                self.b.def_var(idx_var, zero);
                let loop_hdr = self.b.create_block();
                let loop_body = self.b.create_block();
                let drop_bb = self.b.create_block();
                let loop_step = self.b.create_block();
                let after_loop = self.b.create_block();
                self.b.jump(loop_hdr, &[]);
                self.b.switch_to_block(loop_hdr);
                let i = self.b.use_var(idx_var);
                let more = self.b.icmp(IntCC::Ult, i, n);
                self.b.brif(more, loop_body, &[], after_loop, &[]);
                self.b.switch_to_block(loop_body);
                let i_p = self.b.cast(CastOp::Bitcast, Type::Ptr, i);
                let tag_ptr = self.b.binary(BinaryOp::Iadd, ctrl, i_p);
                let tag = self.b.load(Type::I8, MemFlags::aligned(1), tag_ptr, 0);
                let zero8 = self.b.iconst(Type::I8, 0);
                let is_full = self.b.icmp(IntCC::Sge, tag, zero8);
                self.b.brif(is_full, drop_bb, &[], loop_step, &[]);
                self.b.switch_to_block(drop_bb);
                let bucket_ptr = self.emit_bucket_ptr(ctrl, i, elem_size);
                state.depth += 1;
                self.drop_glue_depth(bucket_ptr, rt.elem_ty, state)?;
                state.depth -= 1;
                if !self.dead() {
                    self.b.jump(loop_step, &[]);
                }
                self.b.switch_to_block(loop_step);
                let cur_i = self.b.use_var(idx_var);
                let next_i = self.b.binary(BinaryOp::Iadd, cur_i, one);
                self.b.def_var(idx_var, next_i);
                self.b.jump(loop_hdr, &[]);
                self.b.switch_to_block(after_loop);
            }
            let (ctrl_offset, alloc_size) = self.emit_raw_table_sizes(n, elem_size, table_align);
            let ctrl_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, ctrl_offset);
            let base_ptr = self.b.binary(BinaryOp::Isub, ctrl, ctrl_off_p);
            let align_v = self.b.iconst(Type::I64, table_align as u128);
            self.b.call(dealloc_fn, &[base_ptr, alloc_size, align_v], &[]);
            self.b.jump(done_bb, &[]);
            self.b.switch_to_block(done_bb);
            return Ok(true);
        }
        Ok(false)
    }

    fn emit_bucket_ptr(&mut self, ctrl: Value, idx: Value, elem_size: u64) -> Value {
        if elem_size == 0 {
            return ctrl;
        }
        let one = self.b.iconst(Type::I64, 1);
        let idx1 = self.b.binary(BinaryOp::Iadd, idx, one);
        let es = self.b.iconst(Type::I64, elem_size as u128);
        let off = self.b.binary(BinaryOp::Imul, idx1, es);
        let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
        self.b.binary(BinaryOp::Isub, ctrl, off_p)
    }

    fn emit_raw_table_sizes(&mut self, n: Value, elem_size: u64, table_align: u64) -> (Value, Value) {
        let ctrl_offset = if elem_size == 0 {
            self.b.iconst(Type::I64, 0)
        } else {
            let es = self.b.iconst(Type::I64, elem_size as u128);
            let raw = self.b.binary(BinaryOp::Imul, n, es);
            let align_m1 = self.b.iconst(Type::I64, (table_align - 1) as u128);
            let align_mask = self.b.iconst(Type::I64, (!(table_align - 1)) as u128);
            let added = self.b.binary(BinaryOp::Iadd, raw, align_m1);
            self.b.binary(BinaryOp::Band, added, align_mask)
        };
        let sixteen = self.b.iconst(Type::I64, 16);
        let with_n = self.b.binary(BinaryOp::Iadd, ctrl_offset, n);
        let alloc_size = self.b.binary(BinaryOp::Iadd, with_n, sixteen);
        (ctrl_offset, alloc_size)
    }

    fn emit_bucket_mask_to_capacity(&mut self, mask: Value) -> Value {
        let eight = self.b.iconst(Type::I64, 8);
        let small = self.b.icmp(IntCC::Ult, mask, eight);
        let one = self.b.iconst(Type::I64, 1);
        let n = self.b.binary(BinaryOp::Iadd, mask, one);
        let three = self.b.iconst(Type::I64, 3);
        let div8 = self.b.binary(BinaryOp::Ushr, n, three);
        let seven = self.b.iconst(Type::I64, 7);
        let large_cap = self.b.binary(BinaryOp::Imul, div8, seven);
        self.b.select(small, mask, large_cap)
    }

    fn emit_set_ctrl(&mut self, ctrl: Value, mask: Value, idx: Value, tag: Value) {
        let idx_p = self.b.cast(CastOp::Bitcast, Type::Ptr, idx);
        let p0 = self.b.binary(BinaryOp::Iadd, ctrl, idx_p);
        self.b.store(MemFlags::aligned(1), tag, p0, 0);
        let sixteen = self.b.iconst(Type::I64, 16);
        let sub = self.b.binary(BinaryOp::Isub, idx, sixteen);
        let wrapped = self.b.binary(BinaryOp::Band, sub, mask);
        let mirror = self.b.binary(BinaryOp::Iadd, wrapped, sixteen);
        let mirror_p = self.b.cast(CastOp::Bitcast, Type::Ptr, mirror);
        let p1 = self.b.binary(BinaryOp::Iadd, ctrl, mirror_p);
        self.b.store(MemFlags::aligned(1), tag, p1, 0);
    }

    fn emit_empty_ctrl_ptr(&mut self) -> Value {
        let data_id = self.data_aligned(vec![0xffu8; 16], 16);
        self.b.data_addr(data_id, 0)
    }

    fn emit_alloc_raw_table(&mut self, alloc_fn: FuncId, n: Value, kv_size: u64, kv_align: u64) -> (Value, Value, Value) {
        let table_align = kv_align.max(16);
        let (ctrl_offset, alloc_size) = self.emit_raw_table_sizes(n, kv_size, table_align);
        let align_v = self.b.iconst(Type::I64, table_align as u128);
        let base_ptr = self.b.call(alloc_fn, &[alloc_size, align_v], &[Type::Ptr])[0];
        let ctrl_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, ctrl_offset);
        let ctrl_ptr = self.b.binary(BinaryOp::Iadd, base_ptr, ctrl_off_p);
        let sixteen = self.b.iconst(Type::I64, 16);
        let ctrl_bytes = self.b.binary(BinaryOp::Iadd, n, sixteen);
        let empty_byte = self.b.iconst(Type::I8, 0xff);
        self.b.memset(ctrl_ptr, empty_byte, ctrl_bytes);
        let one = self.b.iconst(Type::I64, 1);
        let mask = self.b.binary(BinaryOp::Isub, n, one);
        let growth = self.emit_bucket_mask_to_capacity(mask);
        (ctrl_ptr, mask, growth)
    }

    fn lower_default_of_ty(&mut self, ty: Ty, expr: u32) -> R<Option<V>> {
        let Some(default_trait) = self.world.path_def("core::default::Default") else {
            return Ok(None);
        };
        let Some(default_method) = self.world.trait_method(default_trait, "default") else {
            return Ok(None);
        };
        if let Some(v) = self.try_lower_default_std(ty, default_method, expr)? {
            return Ok(Some(v));
        }
        if let Some((impl_fn, _)) = self.world.resolve_trait_call(default_method, &[ty])
            && !self.world.ext.def_src.contains_key(&impl_fn)
        {
            let args = self.world.tys.tuple(&[ty]);
            let abi = self.abi_for(default_method, args, expr)?;
            return self.call_args(&abi, &[], ty).map(Some);
        }
        Ok(None)
    }

    fn emit_build_hasher(&mut self, hb_addr: Value, s_ty: Ty, expr: u32) -> R<Option<(Value, Ty)>> {
        if self.world.tys.kind(s_ty) == K::Adt
            && self.world.path(self.world.tys.a(s_ty)) == "core::hash::BuildHasherDefault"
            && !self.world.tys.args_of(s_ty).is_empty()
        {
            let h_ty = self.world.tys.arg(s_ty, 0);
            let Some(h_val) = self.lower_default_of_ty(h_ty, expr)? else {
                return Ok(None);
            };
            let h_lay = self.lay(h_ty)?;
            let h_slot = self.slot(h_lay.size.max(1), h_lay.align)?;
            self.store(Place::Mem(h_slot, None), h_val, h_ty)?;
            return Ok(Some((h_slot, h_ty)));
        }
        let Some(bh_trait) = self.world.path_def("core::hash::BuildHasher") else {
            return Ok(None);
        };
        let Some(bh_method) = self.world.trait_method(bh_trait, "build_hasher") else {
            return Ok(None);
        };
        let Some((impl_fn, impl_args)) = self.world.resolve_trait_call(bh_method, &[s_ty]) else {
            return Ok(None);
        };
        if self.world.ext.def_src.contains_key(&impl_fn) {
            return Ok(None);
        }
        let raw_sig = self.world.def_ty[impl_fn as usize];
        if raw_sig.is_none() || self.world.tys.kind(raw_sig) != K::FnPtr {
            return Ok(None);
        }
        let sig_ty = self.world.subst_ty(raw_sig, &impl_args);
        let sig_ty = self.world.normalize_deep(sig_ty);
        let Some(&ret_ty) = self.world.tys.args_of(sig_ty).last() else {
            return Ok(None);
        };
        let args = self.world.tys.tuple(&impl_args);
        let abi = self.abi_for(impl_fn, args, expr)?;
        let s_ref = self.world.tys.reference(s_ty, false);
        let h_val = self.call_args(&abi, &[(V::Scalar(hb_addr), s_ref)], ret_ty)?;
        let h_lay = self.lay(ret_ty)?;
        let h_slot = self.slot(h_lay.size.max(1), h_lay.align)?;
        self.store(Place::Mem(h_slot, None), h_val, ret_ty)?;
        Ok(Some((h_slot, ret_ty)))
    }

    fn emit_hasher_write_bytes(&mut self, h_slot: Value, h_ty: Ty, ptr: Value, len: Value, expr: u32) -> R<bool> {
        let Some(hasher_trait) = self.world.path_def("core::hash::Hasher") else {
            return Ok(false);
        };
        let Some(write_method) = self.world.trait_method(hasher_trait, "write") else {
            return Ok(false);
        };
        let args = self.world.tys.tuple(&[h_ty]);
        let abi = self.abi_for(write_method, args, expr)?;
        let h_mut = self.world.tys.reference(h_ty, true);
        let slice_u8 = self.world.tys.slice(Tys::U8);
        let bytes_ty = self.world.tys.reference(slice_u8, false);
        let _ = self.call_args(&abi, &[(V::Scalar(h_slot), h_mut), (V::Pair(ptr, len), bytes_ty)], Tys::UNIT)?;
        Ok(true)
    }

    fn emit_hasher_write_int(&mut self, h_slot: Value, h_ty: Ty, val: V, int_ty: Ty, expr: u32) -> R<bool> {
        let method_name = match self.world.tys.kind(int_ty) {
            K::U8 => "write_u8",
            K::U16 => "write_u16",
            K::U32 => "write_u32",
            K::U64 => "write_u64",
            K::U128 => "write_u128",
            K::Usize => "write_usize",
            K::I8 => "write_i8",
            K::I16 => "write_i16",
            K::I32 => "write_i32",
            K::I64 => "write_i64",
            K::I128 => "write_i128",
            K::Isize => "write_isize",
            _ => return Ok(false),
        };
        if let Some(hasher_trait) = self.world.path_def("core::hash::Hasher")
            && let Some(m) = self.world.trait_method(hasher_trait, method_name)
            && let Some((impl_fn, rlist)) = self.world.resolve_trait_call(m, &[h_ty])
        {
            let rargs = self.world.tys.tuple(&rlist);
            if !self.world.ext.def_src.contains_key(&impl_fn) || self.world.ext_mono(impl_fn, rargs).is_some() {
                let args = self.world.tys.tuple(&[h_ty]);
                let abi = self.abi_for(m, args, expr)?;
                let h_mut = self.world.tys.reference(h_ty, true);
                let _ = self.call_args(&abi, &[(V::Scalar(h_slot), h_mut), (val, int_ty)], Tys::UNIT)?;
                return Ok(true);
            }
        }
        let lay = self.lay(int_ty)?;
        let tmp = self.slot(lay.size.max(1), lay.align)?;
        self.store(Place::Mem(tmp, None), val, int_ty)?;
        let len = self.b.iconst(Type::I64, lay.size as u128);
        self.emit_hasher_write_bytes(h_slot, h_ty, tmp, len, expr)
    }

    fn emit_hash_value(&mut self, q_val: V, q_ty: Ty, h_slot: Value, h_ty: Ty, expr: u32) -> R<bool> {
        let mut val = q_val;
        let mut ty = q_ty;
        while self.world.tys.kind(ty).is_ref() && self.world.tys.kind(self.world.tys.inner(ty)).is_ref() {
            let p = self.scalar(val, ty)?;
            ty = self.world.tys.inner(ty);
            val = self.read(Place::Mem(p, None), ty)?;
        }
        if !self.world.tys.kind(ty).is_ref() {
            return Ok(false);
        }
        let inner = self.world.tys.inner(ty);
        let ik = self.world.tys.kind(inner);
        if ik.is_int() {
            let p = self.scalar(val, ty)?;
            let iv = self.read(Place::Mem(p, None), inner)?;
            return self.emit_hasher_write_int(h_slot, h_ty, iv, inner, expr);
        }
        if ik == K::Bool {
            let p = self.scalar(val, ty)?;
            let b = self.b.load(Type::I8, MemFlags::aligned(1), p, 0);
            return self.emit_hasher_write_int(h_slot, h_ty, V::Scalar(b), Tys::U8, expr);
        }
        if ik == K::Char {
            let p = self.scalar(val, ty)?;
            let c = self.b.load(Type::I32, MemFlags::aligned(4), p, 0);
            return self.emit_hasher_write_int(h_slot, h_ty, V::Scalar(c), Tys::U32, expr);
        }
        if ik == K::Str {
            let (sptr, slen) = self.pair(val, ty)?;
            if !self.emit_hasher_write_bytes(h_slot, h_ty, sptr, slen, expr)? {
                return Ok(false);
            }
            let sep = self.b.iconst(Type::I8, 0xff);
            return self.emit_hasher_write_int(h_slot, h_ty, V::Scalar(sep), Tys::U8, expr);
        }
        if ik == K::Adt
            && self.world.prelude_def("String", true) == Some(self.world.tys.a(inner))
            && let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(inner)?
        {
            let p = self.scalar(val, ty)?;
            let sptr = self.b.load(Type::Ptr, MemFlags::aligned(8), p, ptr_off as i32);
            let slen = self.b.load(Type::I64, MemFlags::aligned(8), p, len_off as i32);
            if !self.emit_hasher_write_bytes(h_slot, h_ty, sptr, slen, expr)? {
                return Ok(false);
            }
            let sep = self.b.iconst(Type::I8, 0xff);
            return self.emit_hasher_write_int(h_slot, h_ty, V::Scalar(sep), Tys::U8, expr);
        }
        if ik == K::Tuple {
            let (lay, ftys) = self.field_layout(inner, NONE)?;
            if ftys.is_empty() {
                return Ok(true);
            }
            let base = self.scalar(val, ty)?;
            for (i, &fty) in ftys.iter().enumerate() {
                let fp = self.ptr_add(base, lay.offsets[i]);
                let fref = self.world.tys.reference(fty, false);
                if !self.emit_hash_value(V::Scalar(fp), fref, h_slot, h_ty, expr)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        if let Some(hash_trait) = self.world.path_def("core::hash::Hash")
            && let Some(hash_method) = self.world.trait_method(hash_trait, "hash")
            && let Some((impl_fn, _)) = self.world.resolve_trait_call(hash_method, &[inner, h_ty])
            && !self.world.ext.def_src.contains_key(&impl_fn)
        {
            let args = self.world.tys.tuple(&[inner, h_ty]);
            let abi = self.abi_for(hash_method, args, expr)?;
            let h_mut = self.world.tys.reference(h_ty, true);
            let _ = self.call_args(&abi, &[(val, ty), (V::Scalar(h_slot), h_mut)], Tys::UNIT)?;
            return Ok(true);
        }
        Ok(false)
    }

    fn can_hash_inner_ty(&mut self, inner: Ty, h_ty: Ty) -> R<bool> {
        let ik = self.world.tys.kind(inner);
        if ik.is_int() || matches!(ik, K::Bool | K::Char | K::Str) {
            return Ok(true);
        }
        if ik == K::Adt
            && self.world.prelude_def("String", true) == Some(self.world.tys.a(inner))
            && self.vec_field_offsets(inner)?.is_some()
        {
            return Ok(true);
        }
        if ik == K::Tuple {
            let (_, ftys) = self.field_layout(inner, NONE)?;
            for fty in ftys {
                if !self.can_hash_inner_ty(fty, h_ty)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        if let Some(hash_trait) = self.world.path_def("core::hash::Hash")
            && let Some(hash_method) = self.world.trait_method(hash_trait, "hash")
            && let Some((impl_fn, _)) = self.world.resolve_trait_call(hash_method, &[inner, h_ty])
            && !self.world.ext.def_src.contains_key(&impl_fn)
        {
            return Ok(true);
        }
        Ok(false)
    }

    fn can_compute_hash_ty(&mut self, s_ty: Ty, k_ty: Ty) -> R<bool> {
        let Some(hasher_trait) = self.world.path_def("core::hash::Hasher") else {
            return Ok(false);
        };
        if self.world.trait_method(hasher_trait, "write").is_none() || self.world.trait_method(hasher_trait, "finish").is_none() {
            return Ok(false);
        }
        let h_ty = if self.world.tys.kind(s_ty) == K::Adt
            && self.world.path(self.world.tys.a(s_ty)) == "core::hash::BuildHasherDefault"
            && !self.world.tys.args_of(s_ty).is_empty()
        {
            self.world.tys.arg(s_ty, 0)
        } else {
            let Some(bh_trait) = self.world.path_def("core::hash::BuildHasher") else {
                return Ok(false);
            };
            let Some(bh_method) = self.world.trait_method(bh_trait, "build_hasher") else {
                return Ok(false);
            };
            let Some((impl_fn, impl_args)) = self.world.resolve_trait_call(bh_method, &[s_ty]) else {
                return Ok(false);
            };
            if self.world.ext.def_src.contains_key(&impl_fn) {
                return Ok(false);
            }
            let raw_sig = self.world.def_ty[impl_fn as usize];
            if raw_sig.is_none() || self.world.tys.kind(raw_sig) != K::FnPtr {
                return Ok(false);
            }
            let sig_ty = self.world.subst_ty(raw_sig, &impl_args);
            let sig_ty = self.world.normalize_deep(sig_ty);
            let Some(&ret_ty) = self.world.tys.args_of(sig_ty).last() else {
                return Ok(false);
            };
            ret_ty
        };
        self.can_hash_inner_ty(k_ty, h_ty)
    }

    fn emit_compute_hash(&mut self, hb_addr: Value, s_ty: Ty, q_val: V, q_ty: Ty, expr: u32) -> R<Option<Value>> {
        let Some((h_slot, h_ty)) = self.emit_build_hasher(hb_addr, s_ty, expr)? else {
            return Ok(None);
        };
        if !self.emit_hash_value(q_val, q_ty, h_slot, h_ty, expr)? {
            return Ok(None);
        }
        let Some(hasher_trait) = self.world.path_def("core::hash::Hasher") else {
            return Ok(None);
        };
        let Some(finish_method) = self.world.trait_method(hasher_trait, "finish") else {
            return Ok(None);
        };
        let args = self.world.tys.tuple(&[h_ty]);
        let abi = self.abi_for(finish_method, args, expr)?;
        let h_ref = self.world.tys.reference(h_ty, false);
        let h_out = self.call_args(&abi, &[(V::Scalar(h_slot), h_ref)], Ty(K::U64 as u32))?;
        let hv = self.scalar(h_out, Ty(K::U64 as u32))?;
        Ok(Some(hv))
    }

    fn can_borrow_eq(&mut self, k_ty: Ty, mut qt: Ty) -> bool {
        while self.world.tys.kind(qt).is_ref() && self.world.tys.kind(self.world.tys.inner(qt)).is_ref() {
            qt = self.world.tys.inner(qt);
        }
        if !self.world.tys.kind(qt).is_ref() {
            return false;
        }
        let q_inner = self.world.tys.inner(qt);
        if k_ty == q_inner {
            return true;
        }
        if self.world.tys.kind(k_ty) == K::Adt
            && self.world.prelude_def("String", true) == Some(self.world.tys.a(k_ty))
            && self.world.tys.kind(q_inner) == K::Str
        {
            return true;
        }
        if self.world.tys.kind(k_ty) == K::Adt
            && self.world.prelude_def("Vec", true) == Some(self.world.tys.a(k_ty))
            && self.world.tys.kind(q_inner) == K::Slice
        {
            let args = self.world.tys.args_of(k_ty);
            if !args.is_empty() && self.world.tys.inner(q_inner) == args[0] {
                return true;
            }
        }
        false
    }

    fn emit_borrow_eq(&mut self, k_ptr: Value, k_ty: Ty, q_val: V, q_ty: Ty, expr: u32) -> R<Option<Value>> {
        let mut qv = q_val;
        let mut qt = q_ty;
        while self.world.tys.kind(qt).is_ref() && self.world.tys.kind(self.world.tys.inner(qt)).is_ref() {
            let p = self.scalar(qv, qt)?;
            qt = self.world.tys.inner(qt);
            qv = self.read(Place::Mem(p, None), qt)?;
        }
        if !self.world.tys.kind(qt).is_ref() {
            return Ok(None);
        }
        let q_inner = self.world.tys.inner(qt);
        let k_ref_ty = self.world.tys.reference(k_ty, false);
        if k_ty == q_inner {
            if let Some(eq_v) = self.try_inline_eq((V::Scalar(k_ptr), k_ref_ty), (qv, qt), false, expr)? {
                return self.scalar(eq_v, Tys::BOOL).map(Some);
            }
            if let Some(peq) = self.world.lang_def("eq")
                && let Some(eq_m) = self.world.trait_method(peq, "eq")
            {
                let args = self.world.tys.tuple(&[k_ty, k_ty]);
                let abi = self.abi_for(eq_m, args, expr)?;
                let eq_v = self.call_args(&abi, &[(V::Scalar(k_ptr), k_ref_ty), (qv, qt)], Tys::BOOL)?;
                return self.scalar(eq_v, Tys::BOOL).map(Some);
            }
            return Ok(None);
        }
        if self.world.tys.kind(k_ty) == K::Adt
            && self.world.prelude_def("String", true) == Some(self.world.tys.a(k_ty))
            && self.world.tys.kind(q_inner) == K::Str
            && let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(k_ty)?
        {
            let sptr = self.b.load(Type::Ptr, MemFlags::aligned(8), k_ptr, ptr_off as i32);
            let slen = self.b.load(Type::I64, MemFlags::aligned(8), k_ptr, len_off as i32);
            let str_ref_ty = self.world.tys.reference(Tys::STR, false);
            if let Some(eq_v) = self.try_inline_eq((V::Pair(sptr, slen), str_ref_ty), (qv, qt), false, expr)? {
                return self.scalar(eq_v, Tys::BOOL).map(Some);
            }
        }
        if let Some((ptr_off, _, len_off, elem_ty)) = self.vec_field_offsets(k_ty)?
            && self.world.tys.kind(q_inner) == K::Slice
            && self.world.tys.inner(q_inner) == elem_ty
        {
            let sptr = self.b.load(Type::Ptr, MemFlags::aligned(8), k_ptr, ptr_off as i32);
            let slen = self.b.load(Type::I64, MemFlags::aligned(8), k_ptr, len_off as i32);
            let slice_ref_ty = self.world.tys.reference(q_inner, false);
            if let Some(eq_v) = self.try_inline_eq((V::Pair(sptr, slen), slice_ref_ty), (qv, qt), false, expr)? {
                return self.scalar(eq_v, Tys::BOOL).map(Some);
            }
        }
        Ok(None)
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_probe_find(
        &mut self,
        ctrl: Value,
        mask: Value,
        hash: Value,
        hm: &HashMapLayout,
        q_val: V,
        q_ty: Ty,
        expr: u32,
    ) -> R<Option<(Value, Value, Value)>> {
        if !self.can_borrow_eq(hm.k_ty, q_ty) {
            return Ok(None);
        }
        let found_var = self.b.declare_var(Type::I8);
        let idx_var = self.b.declare_var(Type::I64);
        let bptr_var = self.b.declare_var(Type::Ptr);
        let zero8 = self.b.iconst(Type::I8, 0);
        let one8 = self.b.iconst(Type::I8, 1);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let sixteen = self.b.iconst(Type::I64, 16);
        let null_p = self.b.iconst(Type::Ptr, 0);
        self.b.def_var(found_var, zero8);
        self.b.def_var(idx_var, zero64);
        self.b.def_var(bptr_var, null_p);

        let shift57 = self.b.iconst(Type::I64, 57);
        let h2_64 = self.b.binary(BinaryOp::Ushr, hash, shift57);
        let h2 = self.b.cast(CastOp::Trunc, Type::I8, h2_64);
        let empty_tag = self.b.iconst(Type::I8, 0xff);

        let has_table = self.b.icmp(IntCC::Ne, mask, zero64);
        let start_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(has_table, start_bb, &[], done_bb, &[]);

        self.b.switch_to_block(start_bb);
        let pos_var = self.b.declare_var(Type::I64);
        let stride_var = self.b.declare_var(Type::I64);
        let init_pos = self.b.binary(BinaryOp::Band, hash, mask);
        self.b.def_var(pos_var, init_pos);
        self.b.def_var(stride_var, zero64);

        let outer_bb = self.b.create_block();
        let j_var = self.b.declare_var(Type::I64);
        let saw_empty_var = self.b.declare_var(Type::I8);
        let inner_hdr = self.b.create_block();
        let inner_body = self.b.create_block();
        let tag_match_bb = self.b.create_block();
        let check_empty_bb = self.b.create_block();
        let inner_step = self.b.create_block();
        let after_group = self.b.create_block();
        let hit_bb = self.b.create_block();

        self.b.jump(outer_bb, &[]);
        self.b.switch_to_block(outer_bb);
        self.b.def_var(j_var, zero64);
        self.b.def_var(saw_empty_var, zero8);
        self.b.jump(inner_hdr, &[]);

        self.b.switch_to_block(inner_hdr);
        let j = self.b.use_var(j_var);
        let j_lt = self.b.icmp(IntCC::Ult, j, sixteen);
        self.b.brif(j_lt, inner_body, &[], after_group, &[]);

        self.b.switch_to_block(inner_body);
        let pos = self.b.use_var(pos_var);
        let slot_off = self.b.binary(BinaryOp::Iadd, pos, j);
        let slot_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, slot_off);
        let tag_ptr = self.b.binary(BinaryOp::Iadd, ctrl, slot_off_p);
        let tag = self.b.load(Type::I8, MemFlags::aligned(1), tag_ptr, 0);
        let is_match = self.b.icmp(IntCC::Eq, tag, h2);
        self.b.brif(is_match, tag_match_bb, &[], check_empty_bb, &[]);

        self.b.switch_to_block(tag_match_bb);
        let idx = self.b.binary(BinaryOp::Band, slot_off, mask);
        let bptr = self.emit_bucket_ptr(ctrl, idx, hm.kv_size);
        let k_ptr = self.ptr_add(bptr, hm.k_off);
        let Some(eq_b) = self.emit_borrow_eq(k_ptr, hm.k_ty, q_val, q_ty, expr)? else {
            return Ok(None);
        };
        self.b.brif(eq_b, hit_bb, &[], inner_step, &[]);

        self.b.switch_to_block(hit_bb);
        self.b.def_var(found_var, one8);
        self.b.def_var(idx_var, idx);
        self.b.def_var(bptr_var, bptr);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(check_empty_bb);
        let is_emp = self.b.icmp(IntCC::Eq, tag, empty_tag);
        let cur_emp = self.b.use_var(saw_empty_var);
        let next_emp = self.b.binary(BinaryOp::Bor, cur_emp, is_emp);
        self.b.def_var(saw_empty_var, next_emp);
        self.b.jump(inner_step, &[]);

        self.b.switch_to_block(inner_step);
        let cur_j = self.b.use_var(j_var);
        let next_j = self.b.binary(BinaryOp::Iadd, cur_j, one64);
        self.b.def_var(j_var, next_j);
        self.b.jump(inner_hdr, &[]);

        self.b.switch_to_block(after_group);
        let saw_e = self.b.use_var(saw_empty_var);
        let stop = self.b.icmp(IntCC::Ne, saw_e, zero8);
        let next_probe = self.b.create_block();
        self.b.brif(stop, done_bb, &[], next_probe, &[]);

        self.b.switch_to_block(next_probe);
        let cur_stride = self.b.use_var(stride_var);
        let new_stride = self.b.binary(BinaryOp::Iadd, cur_stride, sixteen);
        self.b.def_var(stride_var, new_stride);
        let cur_pos = self.b.use_var(pos_var);
        let raw_pos = self.b.binary(BinaryOp::Iadd, cur_pos, new_stride);
        let new_pos = self.b.binary(BinaryOp::Band, raw_pos, mask);
        self.b.def_var(pos_var, new_pos);
        self.b.jump(outer_bb, &[]);

        self.b.switch_to_block(done_bb);
        Ok(Some((self.b.use_var(found_var), self.b.use_var(idx_var), self.b.use_var(bptr_var))))
    }

    fn emit_probe_empty_or_deleted(&mut self, ctrl: Value, mask: Value, hash: Value) -> (Value, Value) {
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let sixteen = self.b.iconst(Type::I64, 16);
        let zero8 = self.b.iconst(Type::I8, 0);
        let pos_var = self.b.declare_var(Type::I64);
        let stride_var = self.b.declare_var(Type::I64);
        let j_var = self.b.declare_var(Type::I64);
        let out_idx = self.b.declare_var(Type::I64);
        let out_tag = self.b.declare_var(Type::I8);
        let init_pos = self.b.binary(BinaryOp::Band, hash, mask);
        self.b.def_var(pos_var, init_pos);
        self.b.def_var(stride_var, zero64);

        let outer_bb = self.b.create_block();
        let inner_hdr = self.b.create_block();
        let inner_body = self.b.create_block();
        let inner_step = self.b.create_block();
        let next_probe = self.b.create_block();
        let found_bb = self.b.create_block();

        self.b.jump(outer_bb, &[]);
        self.b.switch_to_block(outer_bb);
        self.b.def_var(j_var, zero64);
        self.b.jump(inner_hdr, &[]);

        self.b.switch_to_block(inner_hdr);
        let j = self.b.use_var(j_var);
        let j_lt = self.b.icmp(IntCC::Ult, j, sixteen);
        self.b.brif(j_lt, inner_body, &[], next_probe, &[]);

        self.b.switch_to_block(inner_body);
        let pos = self.b.use_var(pos_var);
        let slot_off = self.b.binary(BinaryOp::Iadd, pos, j);
        let slot_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, slot_off);
        let tag_ptr = self.b.binary(BinaryOp::Iadd, ctrl, slot_off_p);
        let tag = self.b.load(Type::I8, MemFlags::aligned(1), tag_ptr, 0);
        let is_free = self.b.icmp(IntCC::Slt, tag, zero8);
        self.b.brif(is_free, found_bb, &[], inner_step, &[]);

        self.b.switch_to_block(inner_step);
        let next_j = self.b.binary(BinaryOp::Iadd, j, one64);
        self.b.def_var(j_var, next_j);
        self.b.jump(inner_hdr, &[]);

        self.b.switch_to_block(next_probe);
        let cur_stride = self.b.use_var(stride_var);
        let new_stride = self.b.binary(BinaryOp::Iadd, cur_stride, sixteen);
        self.b.def_var(stride_var, new_stride);
        let cur_pos = self.b.use_var(pos_var);
        let raw_pos = self.b.binary(BinaryOp::Iadd, cur_pos, new_stride);
        let new_pos = self.b.binary(BinaryOp::Band, raw_pos, mask);
        self.b.def_var(pos_var, new_pos);
        self.b.jump(outer_bb, &[]);

        self.b.switch_to_block(found_bb);
        let idx = self.b.binary(BinaryOp::Band, slot_off, mask);
        self.b.def_var(out_idx, idx);
        self.b.def_var(out_tag, tag);
        (self.b.use_var(out_idx), self.b.use_var(out_tag))
    }

    fn emit_hashmap_init(&mut self, hm: &HashMapLayout, ret_ty: Ty, cap_opt: Option<Value>, hb_val: V) -> R<Option<V>> {
        let lay = self.lay(ret_ty)?;
        let slot = self.slot(lay.size.max(1), lay.align)?;
        let hb_ptr = self.ptr_add(slot, hm.hb_off);
        self.store(Place::Mem(hb_ptr, None), hb_val, hm.s_ty)?;
        let empty_ctrl = self.emit_empty_ctrl_ptr();
        let zero = self.b.iconst(Type::I64, 0);
        self.b.store(MemFlags::aligned(8), empty_ctrl, slot, hm.ctrl_off as i32);
        self.b.store(MemFlags::aligned(8), zero, slot, hm.mask_off as i32);
        self.b.store(MemFlags::aligned(8), zero, slot, hm.growth_off as i32);
        self.b.store(MemFlags::aligned(8), zero, slot, hm.items_off as i32);

        if let Some(cap) = cap_opt {
            let Some(alloc_fn) = self.alloc_import("__rust_alloc") else {
                return Ok(None);
            };
            let non_zero = self.b.icmp(IntCC::Ne, cap, zero);
            let alloc_bb = self.b.create_block();
            let done_bb = self.b.create_block();
            self.b.brif(non_zero, alloc_bb, &[], done_bb, &[]);
            self.b.switch_to_block(alloc_bb);
            let four = self.b.iconst(Type::I64, 4);
            let seven = self.b.iconst(Type::I64, 7);
            let eight = self.b.iconst(Type::I64, 8);
            let lt4 = self.b.icmp(IntCC::Ult, cap, four);
            let lt8 = self.b.icmp(IntCC::Ult, cap, eight);
            let cap8 = self.b.binary(BinaryOp::Imul, cap, eight);
            let scaled = self.b.binary(BinaryOp::Udiv, cap8, seven);
            let small_n = self.b.select(lt4, four, eight);
            let min_n = self.b.select(lt8, small_n, scaled);
            let n_var = self.b.declare_var(Type::I64);
            self.b.def_var(n_var, four);
            let pow_hdr = self.b.create_block();
            let pow_step = self.b.create_block();
            let pow_done = self.b.create_block();
            self.b.jump(pow_hdr, &[]);
            self.b.switch_to_block(pow_hdr);
            let cur_n = self.b.use_var(n_var);
            let need_more = self.b.icmp(IntCC::Ult, cur_n, min_n);
            self.b.brif(need_more, pow_step, &[], pow_done, &[]);
            self.b.switch_to_block(pow_step);
            let one = self.b.iconst(Type::I64, 1);
            let next_n = self.b.binary(BinaryOp::Ishl, cur_n, one);
            self.b.def_var(n_var, next_n);
            self.b.jump(pow_hdr, &[]);
            self.b.switch_to_block(pow_done);
            let final_n = self.b.use_var(n_var);
            let (ctrl_ptr, mask, growth) = self.emit_alloc_raw_table(alloc_fn, final_n, hm.kv_size, hm.kv_align);
            self.b.store(MemFlags::aligned(8), ctrl_ptr, slot, hm.ctrl_off as i32);
            self.b.store(MemFlags::aligned(8), mask, slot, hm.mask_off as i32);
            self.b.store(MemFlags::aligned(8), growth, slot, hm.growth_off as i32);
            self.b.jump(done_bb, &[]);
            self.b.switch_to_block(done_bb);
        }
        self.canonical_owned(slot, ret_ty).map(Some)
    }

    pub(super) fn try_lower_hashmap_default(&mut self, ty: Ty, expr: u32) -> R<Option<V>> {
        let Some(hm) = self.hash_map_layout(ty)? else {
            return Ok(None);
        };
        let Some(hb_val) = self.lower_default_of_ty(hm.s_ty, expr)? else {
            return Ok(None);
        };
        self.emit_hashmap_init(&hm, ty, None, hb_val)
    }

    pub(super) fn try_emit_exact_iter_len(&mut self, addr: Value, inner: Ty) -> R<Option<Value>> {
        if self.world.tys.kind(inner) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(inner);
        if self.world.lang_def("Range") == Some(adt) && self.world.tys.args_of(inner).len() == 1 {
            let elem = self.world.tys.arg(inner, 0);
            let ek = self.world.tys.kind(elem);
            if ek.is_int()
                && !matches!(ek, K::I128 | K::U128)
                && let (Some((s_off, _)), Some((e_off, _))) =
                    (self.field_offset_by_name(inner, "start")?, self.field_offset_by_name(inner, "end")?)
            {
                let s_ptr = self.ptr_add(addr, s_off);
                let e_ptr = self.ptr_add(addr, e_off);
                let sv = self.read(Place::Mem(s_ptr, None), elem)?;
                let ev = self.read(Place::Mem(e_ptr, None), elem)?;
                let ss = self.scalar(sv, elem)?;
                let es = self.scalar(ev, elem)?;
                let cc = if ek.is_signed() { IntCC::Sge } else { IntCC::Uge };
                let ge = self.b.icmp(cc, es, ss);
                let diff = self.b.binary(BinaryOp::Isub, es, ss);
                let ir_t = self.b.body.value_type(diff);
                let zero = self.b.iconst(ir_t, 0);
                let res = self.b.select(ge, diff, zero);
                let out = if ir_t == Type::I64 {
                    res
                } else {
                    self.b.cast(CastOp::Zext, Type::I64, res)
                };
                return Ok(Some(out));
            }
        }
        if let Some(arr) = self.array_into_iter_offsets(inner)? {
            let s = self.b.load(Type::I64, MemFlags::aligned(8), addr, arr.start_off as i32);
            let e = self.b.load(Type::I64, MemFlags::aligned(8), addr, arr.end_off as i32);
            let diff = self.b.binary(BinaryOp::Isub, e, s);
            return Ok(Some(diff));
        }
        if let Some((ptr_off, end_off, elem_ty, _)) = self.slice_iter_offsets(inner)? {
            let p = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
            let e = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, end_off as i32);
            let p64 = self.b.cast(CastOp::Bitcast, Type::I64, p);
            let e64 = self.b.cast(CastOp::Bitcast, Type::I64, e);
            let diff = self.b.binary(BinaryOp::Isub, e64, p64);
            let elem_lay = self.lay(elem_ty)?;
            let out = if elem_lay.size <= 1 {
                diff
            } else {
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                self.b.binary(BinaryOp::Udiv, diff, es)
            };
            return Ok(Some(out));
        }
        if let Some(vi) = self.vec_into_iter_offsets(inner)? {
            let p = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, vi.ptr_off as i32);
            let e = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, vi.end_off as i32);
            let p64 = self.b.cast(CastOp::Bitcast, Type::I64, p);
            let e64 = self.b.cast(CastOp::Bitcast, Type::I64, e);
            let diff = self.b.binary(BinaryOp::Isub, e64, p64);
            let elem_lay = self.lay(vi.elem_ty)?;
            let out = if elem_lay.size <= 1 {
                diff
            } else {
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                self.b.binary(BinaryOp::Udiv, diff, es)
            };
            return Ok(Some(out));
        }
        if let Some(m) = self.map_iter_offsets(inner)? {
            let sub = self.ptr_add(addr, m.iter_off);
            return self.try_emit_exact_iter_len(sub, m.iter_ty);
        }
        if let Some((iter_off, _, inner_ty)) = self.enumerate_iter_offsets(inner)? {
            let sub = self.ptr_add(addr, iter_off);
            return self.try_emit_exact_iter_len(sub, inner_ty);
        }
        if let Some(rv) = self.rev_iter_offsets(inner)? {
            let sub = self.ptr_add(addr, rv.iter_off);
            return self.try_emit_exact_iter_len(sub, rv.inner_ty);
        }
        if let Some((_, _, idx_off, len_off, _, _)) = self.zip_iter_offsets(inner)? {
            let idx = self.b.load(Type::I64, MemFlags::aligned(8), addr, idx_off as i32);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
            let has = self.b.icmp(IntCC::Ugt, len, idx);
            let diff = self.b.binary(BinaryOp::Isub, len, idx);
            let zero = self.b.iconst(Type::I64, 0);
            return Ok(Some(self.b.select(has, diff, zero)));
        }
        Ok(None)
    }

    pub(super) fn try_lower_sync_or_map_call(&mut self, def: u32, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let name = self.world.name(def).to_string();
        if name == "default"
            && values.is_empty()
            && let Some(v) = self.try_lower_default_std(ret_ty, def, expr)?
        {
            return Ok(Some(v));
        }
        if let Some(v) = self.try_lower_btree_call(def, values, ret_ty, expr)? {
            return Ok(Some(v));
        }
        if name == "new" && values.len() == 1 {
            if let Some(rw) = self.rwlock_offsets(ret_ty)?
                && values[0].1 == rw.data_ty
            {
                let lay = self.lay(ret_ty)?;
                let slot = self.slot(lay.size.max(1), lay.align)?;
                let zero32 = self.b.iconst(Type::I32, 0);
                let zero8 = self.b.iconst(Type::I8, 0);
                self.b
                    .store(MemFlags::aligned(4), zero32, slot, (rw.inner_off + rw.state_off) as i32);
                self.b
                    .store(MemFlags::aligned(4), zero32, slot, (rw.inner_off + rw.notify_off) as i32);
                self.b.store(MemFlags::aligned(1), zero8, slot, rw.poison_off as i32);
                let data_ptr = self.ptr_add(slot, rw.data_off);
                self.store(Place::Mem(data_ptr, None), values[0].0, rw.data_ty)?;
                return self.canonical_owned(slot, ret_ty).map(Some);
            }
            if let Some(mx) = self.mutex_offsets(ret_ty)?
                && values[0].1 == mx.data_ty
            {
                let lay = self.lay(ret_ty)?;
                let slot = self.slot(lay.size.max(1), lay.align)?;
                let zero32 = self.b.iconst(Type::I32, 0);
                let zero8 = self.b.iconst(Type::I8, 0);
                self.b
                    .store(MemFlags::aligned(4), zero32, slot, (mx.inner_off + mx.futex_field_off) as i32);
                self.b.store(MemFlags::aligned(1), zero8, slot, mx.poison_off as i32);
                let data_ptr = self.ptr_add(slot, mx.data_off);
                self.store(Place::Mem(data_ptr, None), values[0].0, mx.data_ty)?;
                return self.canonical_owned(slot, ret_ty).map(Some);
            }
        }
        if let Some(hm) = self.hash_map_layout(ret_ty)? {
            if name == "with_capacity_and_hasher" && values.len() == 2 && values[0].1 == Tys::USIZE && values[1].1 == hm.s_ty {
                let cap = self.scalar(values[0].0, Tys::USIZE)?;
                return self.emit_hashmap_init(&hm, ret_ty, Some(cap), values[1].0);
            }
            if name == "with_hasher" && values.len() == 1 && values[0].1 == hm.s_ty {
                return self.emit_hashmap_init(&hm, ret_ty, None, values[0].0);
            }
            if name == "new"
                && values.is_empty()
                && let Some(hb_val) = self.lower_default_of_ty(hm.s_ty, expr)?
            {
                return self.emit_hashmap_init(&hm, ret_ty, None, hb_val);
            }
            if name == "with_capacity"
                && values.len() == 1
                && values[0].1 == Tys::USIZE
                && let Some(hb_val) = self.lower_default_of_ty(hm.s_ty, expr)?
            {
                let cap = self.scalar(values[0].0, Tys::USIZE)?;
                return self.emit_hashmap_init(&hm, ret_ty, Some(cap), hb_val);
            }
        }
        Ok(None)
    }

    fn emit_is_utf8_char_boundary(&mut self, ptr: Value, len: Value, idx: Value) -> Value {
        let at_end = self.b.icmp(IntCC::Eq, idx, len);
        let res_var = self.b.declare_var(Type::I8);
        let one8 = self.b.iconst(Type::I8, 1);
        self.b.def_var(res_var, one8);
        let check_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(at_end, done_bb, &[], check_bb, &[]);
        self.b.switch_to_block(check_bb);
        let idx_p = self.b.cast(CastOp::Bitcast, Type::Ptr, idx);
        let bp = self.b.binary(BinaryOp::Iadd, ptr, idx_p);
        let byte = self.b.load(Type::I8, MemFlags::aligned(1), bp, 0);
        let neg64 = self.b.iconst(Type::I8, (-64i8 as u8) as u128);
        let ok = self.b.icmp(IntCC::Sge, byte, neg64);
        self.b.def_var(res_var, ok);
        self.b.jump(done_bb, &[]);
        self.b.switch_to_block(done_bb);
        self.b.use_var(res_var)
    }

    fn try_lower_str_get(&mut self, str_val: V, str_ty: Ty, idx_val: V, idx_ty: Ty, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if self.world.tys.kind(ret_ty) != K::Adt
            || self.world.prelude_def("Option", true) != Some(self.world.tys.a(ret_ty))
            || self.world.tys.kind(idx_ty) != K::Adt
        {
            return Ok(None);
        }
        let opt_def = self.world.tys.a(ret_ty);
        let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
            return Ok(None);
        };
        let Some(none_v) = self.adt_variant_by_name(opt_def, "None") else {
            return Ok(None);
        };
        let (ptr, len) = self.pair(str_val, str_ty)?;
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
        } else {
            return Ok(None);
        };

        let dest = self.dest(ret_ty)?;
        let le_ok = self.b.icmp(IntCC::Ule, lo, hi);
        let hi_ok = self.b.icmp(IntCC::Ule, hi, len);
        let b0 = self.b.binary(BinaryOp::Band, le_ok, hi_ok);
        let b1 = self.b.binary(BinaryOp::Band, b0, extra_ok);
        let check_lo_bb = self.b.create_block();
        let check_hi_bb = self.b.create_block();
        let some_bb = self.b.create_block();
        let none_bb = self.b.create_block();
        let done_bb = self.b.create_block();

        self.b.brif(b1, check_lo_bb, &[], none_bb, &[]);
        self.b.switch_to_block(check_lo_bb);
        let lo_cb = self.emit_is_utf8_char_boundary(ptr, len, lo);
        self.b.brif(lo_cb, check_hi_bb, &[], none_bb, &[]);
        self.b.switch_to_block(check_hi_bb);
        let hi_cb = self.emit_is_utf8_char_boundary(ptr, len, hi);
        self.b.brif(hi_cb, some_bb, &[], none_bb, &[]);

        self.b.switch_to_block(some_bb);
        let lo_p = self.b.cast(CastOp::Bitcast, Type::Ptr, lo);
        let sub_ptr = self.b.binary(BinaryOp::Iadd, ptr, lo_p);
        let sub_len = self.b.binary(BinaryOp::Isub, hi, lo);
        let sv = self.construct(ret_ty, some_v, &[V::Pair(sub_ptr, sub_len)])?;
        if let Some(d) = dest {
            self.store(d, sv, ret_ty)?;
        }
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(none_bb);
        let nv = self.construct(ret_ty, none_v, &[])?;
        if let Some(d) = dest {
            self.store(d, nv, ret_ty)?;
        }
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    pub(super) fn try_lower_sync_map_str_cmp_method(&mut self, def: u32, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if values.is_empty() {
            return Ok(None);
        }
        let name = self.world.name(def).to_string();
        let recv_ty = values[0].1;
        let rk = self.world.tys.kind(recv_ty);

        if name == "hash"
            && values.len() == 2
            && ret_ty == Tys::UNIT
            && rk.is_ref()
            && self.world.tys.kind(values[1].1) == K::RefMut
            && self.world.path(def) == "core::hash::Hash::hash"
        {
            let h_ty = self.world.tys.inner(values[1].1);
            let mut inner = self.world.tys.inner(recv_ty);
            while self.world.tys.kind(inner).is_ref() {
                inner = self.world.tys.inner(inner);
            }
            let ik = self.world.tys.kind(inner);
            let builtin = ik.is_int()
                || matches!(ik, K::Bool | K::Char | K::Str)
                || (ik == K::Adt && self.world.prelude_def("String", true) == Some(self.world.tys.a(inner)))
                || (ik == K::Tuple
                    && self
                        .world
                        .tys
                        .args_small(inner)
                        .iter()
                        .all(|&ft| self.can_hash_inner_ty(ft, h_ty).unwrap_or(false)));
            if builtin
                && let Some(hasher_trait) = self.world.path_def("core::hash::Hasher")
                && let Some(w_method) = self.world.trait_method(hasher_trait, "write")
                && let Some((w_fn, w_args)) = self.world.resolve_trait_call(w_method, &[h_ty])
            {
                let w_tuple = self.world.tys.tuple(&w_args);
                if !self.world.ext.def_src.contains_key(&w_fn) || self.world.ext_mono(w_fn, w_tuple).is_some() {
                    let h_slot = self.scalar(values[1].0, values[1].1)?;
                    if self.emit_hash_value(values[0].0, recv_ty, h_slot, h_ty, expr)? {
                        return Ok(Some(V::Zst));
                    }
                }
            }
        }

        if values.len() == 2
            && ret_ty == Tys::BOOL
            && matches!(name.as_str(), "lt" | "le" | "gt" | "ge")
            && let Some(v) = self.try_inline_partial_ord(values[0], values[1], name.as_str(), expr)?
        {
            return Ok(Some(v));
        }
        if let Some(v) = self.try_lower_btree_method(def, values, ret_ty, expr)? {
            return Ok(Some(v));
        }

        if values.len() == 1
            && name == "build_hasher"
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path(self.world.tys.a(self.world.tys.inner(recv_ty))) == "core::hash::BuildHasherDefault"
            && let Some(v) = self.lower_default_of_ty(ret_ty, expr)?
        {
            return Ok(Some(v));
        }

        if values.len() == 1 && name == "len" && ret_ty == Tys::USIZE && rk.is_ref() {
            let inner = self.world.tys.inner(recv_ty);
            if self.world.tys.kind(inner) == K::Adt {
                let addr = self.scalar(values[0].0, recv_ty)?;
                if let Some(out) = self.try_emit_exact_iter_len(addr, inner)? {
                    return Ok(Some(V::Scalar(out)));
                }
            }
        }

        if values.len() == 2
            && name == "get"
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Str
            && let Some(v) = self.try_lower_str_get(values[0].0, recv_ty, values[1].0, values[1].1, ret_ty, expr)?
        {
            return Ok(Some(v));
        }

        if values.len() == 1 && matches!(name.as_str(), "deref" | "deref_mut") && rk.is_ref() && self.world.tys.kind(ret_ty).is_ref() {
            let cur_ty = self.world.tys.inner(recv_ty);
            let target = self.world.tys.inner(ret_ty);
            let addr = self.scalar(values[0].0, recv_ty)?;
            if let Some(v) = self.try_inline_sync_guard_deref(addr, cur_ty, target)? {
                return Ok(Some(v));
            }
        }

        if values.len() == 1 && name == "into_inner" {
            if let Some(mx) = self.mutex_offsets(recv_ty)? {
                let p = self.spill(values[0].0, recv_ty)?;
                let addr = self.place_addr(p, recv_ty, expr)?;
                let p_ptr = self.ptr_add(addr, mx.poison_off);
                let poisoned = self.b.atomic_load(Type::I8, AtomicOrdering::Relaxed, p_ptr);
                let d_ptr = self.ptr_add(addr, mx.data_off);
                let data_val = self.read(Place::Mem(d_ptr, None), mx.data_ty)?;
                return self.wrap_lock_result(data_val, mx.data_ty, poisoned, ret_ty, expr);
            }
            if let Some(rw) = self.rwlock_offsets(recv_ty)? {
                let p = self.spill(values[0].0, recv_ty)?;
                let addr = self.place_addr(p, recv_ty, expr)?;
                let p_ptr = self.ptr_add(addr, rw.poison_off);
                let poisoned = self.b.atomic_load(Type::I8, AtomicOrdering::Relaxed, p_ptr);
                let d_ptr = self.ptr_add(addr, rw.data_off);
                let data_val = self.read(Place::Mem(d_ptr, None), rw.data_ty)?;
                return self.wrap_lock_result(data_val, rw.data_ty, poisoned, ret_ty, expr);
            }
        }

        if rk.is_ref() {
            let inner_ty = self.world.tys.inner(recv_ty);
            if values.len() == 1
                && matches!(name.as_str(), "read" | "write")
                && let Some(rw) = self.rwlock_offsets(inner_ty)?
                && self.world.tys.kind(ret_ty) == K::Adt
                && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
                && self.world.tys.args_of(ret_ty).len() == 2
            {
                let guard_ty = self.world.tys.arg(ret_ty, 0);
                let self_ptr = self.scalar(values[0].0, recv_ty)?;
                let inner_ptr = self.ptr_add(self_ptr, rw.inner_off);
                let state_ptr = self.ptr_add(inner_ptr, rw.state_off);
                let futex_ref_ty = self.world.tys.reference(rw.futex_ty, false);
                if name == "read" {
                    let Some((g_data_off, _)) = self.field_offset_by_name(guard_ty, "data")? else {
                        return Ok(None);
                    };
                    let Some((g_lock_off, _)) = self.field_offset_by_name(guard_ty, "inner_lock")? else {
                        return Ok(None);
                    };
                    let cur = self.b.atomic_load(Type::I32, AtomicOrdering::Relaxed, state_ptr);
                    let max_r = self.b.iconst(Type::I32, 0x3fff_fffe);
                    let one32 = self.b.iconst(Type::I32, 1);
                    let can_fast = self.b.icmp(IntCC::Ult, cur, max_r);
                    let cas_bb = self.b.create_block();
                    let slow_bb = self.b.create_block();
                    let acq_bb = self.b.create_block();
                    self.b.brif(can_fast, cas_bb, &[], slow_bb, &[]);
                    self.b.switch_to_block(cas_bb);
                    let next = self.b.binary(BinaryOp::Iadd, cur, one32);
                    let (_, ok) = self
                        .b
                        .atomic_cas(AtomicOrdering::Acquire, AtomicOrdering::Relaxed, state_ptr, cur, next);
                    self.b.brif(ok, acq_bb, &[], slow_bb, &[]);
                    self.b.switch_to_block(slow_bb);
                    self.b.set_cold(slow_bb);
                    if self
                        .call_ext_method(
                            rw.futex_ty,
                            "read_contended",
                            &[(V::Scalar(inner_ptr), futex_ref_ty)],
                            Tys::UNIT,
                            expr,
                        )?
                        .is_none()
                    {
                        return Ok(None);
                    }
                    if !self.dead() {
                        self.b.jump(acq_bb, &[]);
                    }
                    self.b.switch_to_block(acq_bb);
                    let g_lay = self.lay(guard_ty)?;
                    let g_slot = self.slot(g_lay.size.max(1), g_lay.align)?;
                    let data_ptr = self.ptr_add(self_ptr, rw.data_off);
                    self.b.store(MemFlags::aligned(8), data_ptr, g_slot, g_data_off as i32);
                    self.b.store(MemFlags::aligned(8), inner_ptr, g_slot, g_lock_off as i32);
                    let guard_val = self.canonical_owned(g_slot, guard_ty)?;
                    let p_ptr = self.ptr_add(self_ptr, rw.poison_off);
                    let poisoned = self.b.atomic_load(Type::I8, AtomicOrdering::Relaxed, p_ptr);
                    return self.wrap_lock_result(guard_val, guard_ty, poisoned, ret_ty, expr);
                } else {
                    let Some((g_lock_off, _)) = self.field_offset_by_name(guard_ty, "lock")? else {
                        return Ok(None);
                    };
                    let Some((g_poison_off, _)) = self.field_offset_by_name(guard_ty, "poison")? else {
                        return Ok(None);
                    };
                    let zero32 = self.b.iconst(Type::I32, 0);
                    let write_locked = self.b.iconst(Type::I32, 0x3fff_ffff);
                    let (_, ok) = self
                        .b
                        .atomic_cas(AtomicOrdering::Acquire, AtomicOrdering::Relaxed, state_ptr, zero32, write_locked);
                    let slow_bb = self.b.create_block();
                    let acq_bb = self.b.create_block();
                    self.b.brif(ok, acq_bb, &[], slow_bb, &[]);
                    self.b.switch_to_block(slow_bb);
                    self.b.set_cold(slow_bb);
                    if self
                        .call_ext_method(
                            rw.futex_ty,
                            "write_contended",
                            &[(V::Scalar(inner_ptr), futex_ref_ty)],
                            Tys::UNIT,
                            expr,
                        )?
                        .is_none()
                    {
                        return Ok(None);
                    }
                    if !self.dead() {
                        self.b.jump(acq_bb, &[]);
                    }
                    self.b.switch_to_block(acq_bb);
                    let panicking = self.emit_panicking_flag(expr)?;
                    let g_lay = self.lay(guard_ty)?;
                    let g_slot = self.slot(g_lay.size.max(1), g_lay.align)?;
                    self.b.store(MemFlags::aligned(8), self_ptr, g_slot, g_lock_off as i32);
                    self.b.store(MemFlags::aligned(1), panicking, g_slot, g_poison_off as i32);
                    let guard_val = self.canonical_owned(g_slot, guard_ty)?;
                    let p_ptr = self.ptr_add(self_ptr, rw.poison_off);
                    let poisoned = self.b.atomic_load(Type::I8, AtomicOrdering::Relaxed, p_ptr);
                    return self.wrap_lock_result(guard_val, guard_ty, poisoned, ret_ty, expr);
                }
            }

            if values.len() == 1
                && name == "lock"
                && let Some(mx) = self.mutex_offsets(inner_ty)?
                && self.world.tys.kind(ret_ty) == K::Adt
                && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
                && self.world.tys.args_of(ret_ty).len() == 2
            {
                let guard_ty = self.world.tys.arg(ret_ty, 0);
                let Some((g_lock_off, _)) = self.field_offset_by_name(guard_ty, "lock")? else {
                    return Ok(None);
                };
                let Some((g_poison_off, _)) = self.field_offset_by_name(guard_ty, "poison")? else {
                    return Ok(None);
                };
                let self_ptr = self.scalar(values[0].0, recv_ty)?;
                let inner_ptr = self.ptr_add(self_ptr, mx.inner_off);
                let futex_ptr = self.ptr_add(inner_ptr, mx.futex_field_off);
                let futex_ref_ty = self.world.tys.reference(mx.futex_ty, false);
                let zero32 = self.b.iconst(Type::I32, 0);
                let one32 = self.b.iconst(Type::I32, 1);
                let (_, ok) = self
                    .b
                    .atomic_cas(AtomicOrdering::Acquire, AtomicOrdering::Relaxed, futex_ptr, zero32, one32);
                let slow_bb = self.b.create_block();
                let acq_bb = self.b.create_block();
                self.b.brif(ok, acq_bb, &[], slow_bb, &[]);
                self.b.switch_to_block(slow_bb);
                self.b.set_cold(slow_bb);
                if self
                    .call_ext_method(
                        mx.futex_ty,
                        "lock_contended",
                        &[(V::Scalar(inner_ptr), futex_ref_ty)],
                        Tys::UNIT,
                        expr,
                    )?
                    .is_none()
                {
                    return Ok(None);
                }
                if !self.dead() {
                    self.b.jump(acq_bb, &[]);
                }
                self.b.switch_to_block(acq_bb);
                let panicking = self.emit_panicking_flag(expr)?;
                let g_lay = self.lay(guard_ty)?;
                let g_slot = self.slot(g_lay.size.max(1), g_lay.align)?;
                self.b.store(MemFlags::aligned(8), self_ptr, g_slot, g_lock_off as i32);
                self.b.store(MemFlags::aligned(1), panicking, g_slot, g_poison_off as i32);
                let guard_val = self.canonical_owned(g_slot, guard_ty)?;
                let p_ptr = self.ptr_add(self_ptr, mx.poison_off);
                let poisoned = self.b.atomic_load(Type::I8, AtomicOrdering::Relaxed, p_ptr);
                return self.wrap_lock_result(guard_val, guard_ty, poisoned, ret_ty, expr);
            }

            if let Some(hm) = self.hash_map_layout(inner_ty)? {
                let map_ptr = self.scalar(values[0].0, recv_ty)?;
                match name.as_str() {
                    "len" if values.len() == 1 && ret_ty == Tys::USIZE => {
                        let items = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.items_off as i32);
                        return Ok(Some(V::Scalar(items)));
                    }
                    "is_empty" if values.len() == 1 && ret_ty == Tys::BOOL => {
                        let items = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.items_off as i32);
                        let zero = self.b.iconst(Type::I64, 0);
                        return Ok(Some(V::Scalar(self.b.icmp(IntCC::Eq, items, zero))));
                    }
                    "contains_key" if values.len() == 2 && ret_ty == Tys::BOOL => {
                        let hb_addr = self.ptr_add(map_ptr, hm.hb_off);
                        let Some(hash) = self.emit_compute_hash(hb_addr, hm.s_ty, values[1].0, values[1].1, expr)? else {
                            return Ok(None);
                        };
                        let ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, hm.ctrl_off as i32);
                        let mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.mask_off as i32);
                        let Some((found, _, _)) = self.emit_probe_find(ctrl, mask, hash, &hm, values[1].0, values[1].1, expr)? else {
                            return Ok(None);
                        };
                        return Ok(Some(V::Scalar(found)));
                    }
                    "get" | "get_mut" if values.len() == 2 => {
                        if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(ret_ty))
                        {
                            return Ok(None);
                        }
                        let opt_def = self.world.tys.a(ret_ty);
                        let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
                            return Ok(None);
                        };
                        let Some(none_v) = self.adt_variant_by_name(opt_def, "None") else {
                            return Ok(None);
                        };
                        let hb_addr = self.ptr_add(map_ptr, hm.hb_off);
                        let Some(hash) = self.emit_compute_hash(hb_addr, hm.s_ty, values[1].0, values[1].1, expr)? else {
                            return Ok(None);
                        };
                        let ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, hm.ctrl_off as i32);
                        let mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.mask_off as i32);
                        let Some((found, _, bptr)) = self.emit_probe_find(ctrl, mask, hash, &hm, values[1].0, values[1].1, expr)? else {
                            return Ok(None);
                        };
                        let dest = self.dest(ret_ty)?;
                        let some_bb = self.b.create_block();
                        let none_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        self.b.brif(found, some_bb, &[], none_bb, &[]);
                        self.b.switch_to_block(some_bb);
                        let v_ptr = self.ptr_add(bptr, hm.v_off);
                        let sv = self.construct(ret_ty, some_v, &[V::Scalar(v_ptr)])?;
                        if let Some(d) = dest {
                            self.store(d, sv, ret_ty)?;
                        }
                        self.b.jump(done_bb, &[]);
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
                    "insert" if values.len() == 3 && values[1].1 == hm.k_ty && values[2].1 == hm.v_ty => {
                        if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(ret_ty))
                        {
                            return Ok(None);
                        }
                        let Some(alloc_fn) = self.alloc_import("__rust_alloc") else {
                            return Ok(None);
                        };
                        let Some(dealloc_fn) = self.alloc_import("__rust_dealloc") else {
                            return Ok(None);
                        };
                        let opt_def = self.world.tys.a(ret_ty);
                        let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
                            return Ok(None);
                        };
                        let Some(none_v) = self.adt_variant_by_name(opt_def, "None") else {
                            return Ok(None);
                        };
                        let k_lay = self.lay(hm.k_ty)?;
                        let k_slot = self.slot(k_lay.size.max(1), k_lay.align)?;
                        self.store(Place::Mem(k_slot, None), values[1].0, hm.k_ty)?;
                        let k_ref_ty = self.world.tys.reference(hm.k_ty, false);
                        let hb_addr = self.ptr_add(map_ptr, hm.hb_off);
                        let Some(hash) = self.emit_compute_hash(hb_addr, hm.s_ty, V::Scalar(k_slot), k_ref_ty, expr)? else {
                            return Ok(None);
                        };
                        let ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, hm.ctrl_off as i32);
                        let mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.mask_off as i32);
                        let Some((found, _, bptr)) = self.emit_probe_find(ctrl, mask, hash, &hm, V::Scalar(k_slot), k_ref_ty, expr)? else {
                            return Ok(None);
                        };
                        let dest = self.dest(ret_ty)?;
                        let replace_bb = self.b.create_block();
                        let insert_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        self.b.brif(found, replace_bb, &[], insert_bb, &[]);

                        self.b.switch_to_block(replace_bb);
                        let v_ptr = self.ptr_add(bptr, hm.v_off);
                        let old_v = self.read(Place::Mem(v_ptr, None), hm.v_ty)?;
                        self.store(Place::Mem(v_ptr, None), values[2].0, hm.v_ty)?;
                        if self.needs_drop(hm.k_ty)? {
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(k_slot, hm.k_ty, pad)?;
                        }
                        if !self.dead() {
                            let sv = self.construct(ret_ty, some_v, &[old_v])?;
                            if let Some(d) = dest {
                                self.store(d, sv, ret_ty)?;
                            }
                            self.b.jump(done_bb, &[]);
                        }

                        self.b.switch_to_block(insert_bb);
                        let growth = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.growth_off as i32);
                        let zero64 = self.b.iconst(Type::I64, 0);
                        let one64 = self.b.iconst(Type::I64, 1);
                        let need_grow = self.b.icmp(IntCC::Eq, growth, zero64);
                        let grow_bb = self.b.create_block();
                        let place_bb = self.b.create_block();
                        self.b.brif(need_grow, grow_bb, &[], place_bb, &[]);

                        self.b.switch_to_block(grow_bb);
                        self.b.set_cold(grow_bb);
                        let old_ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, hm.ctrl_off as i32);
                        let old_mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.mask_off as i32);
                        let old_is_empty = self.b.icmp(IntCC::Eq, old_mask, zero64);
                        let four64 = self.b.iconst(Type::I64, 4);
                        let old_n = self.b.binary(BinaryOp::Iadd, old_mask, one64);
                        let doubled_n = self.b.binary(BinaryOp::Ishl, old_n, one64);
                        let new_n = self.b.select(old_is_empty, four64, doubled_n);
                        let (new_ctrl, new_mask, init_growth) = self.emit_alloc_raw_table(alloc_fn, new_n, hm.kv_size, hm.kv_align);
                        let new_growth_var = self.b.declare_var(Type::I64);
                        self.b.def_var(new_growth_var, init_growth);
                        let copy_old_bb = self.b.create_block();
                        let commit_grow_bb = self.b.create_block();
                        self.b.brif(old_is_empty, commit_grow_bb, &[], copy_old_bb, &[]);

                        self.b.switch_to_block(copy_old_bb);
                        let oi_var = self.b.declare_var(Type::I64);
                        self.b.def_var(oi_var, zero64);
                        let rehash_hdr = self.b.create_block();
                        let rehash_body = self.b.create_block();
                        let rehash_move = self.b.create_block();
                        let rehash_step = self.b.create_block();
                        let rehash_free = self.b.create_block();
                        self.b.jump(rehash_hdr, &[]);
                        self.b.switch_to_block(rehash_hdr);
                        let oi = self.b.use_var(oi_var);
                        let more = self.b.icmp(IntCC::Ult, oi, old_n);
                        self.b.brif(more, rehash_body, &[], rehash_free, &[]);
                        self.b.switch_to_block(rehash_body);
                        let oi_p = self.b.cast(CastOp::Bitcast, Type::Ptr, oi);
                        let otag_ptr = self.b.binary(BinaryOp::Iadd, old_ctrl, oi_p);
                        let otag = self.b.load(Type::I8, MemFlags::aligned(1), otag_ptr, 0);
                        let zero8 = self.b.iconst(Type::I8, 0);
                        let is_full = self.b.icmp(IntCC::Sge, otag, zero8);
                        self.b.brif(is_full, rehash_move, &[], rehash_step, &[]);
                        self.b.switch_to_block(rehash_move);
                        let old_bptr = self.emit_bucket_ptr(old_ctrl, oi, hm.kv_size);
                        let old_kptr = self.ptr_add(old_bptr, hm.k_off);
                        let Some(eh) = self.emit_compute_hash(hb_addr, hm.s_ty, V::Scalar(old_kptr), k_ref_ty, expr)? else {
                            return Ok(None);
                        };
                        let shift57 = self.b.iconst(Type::I64, 57);
                        let eh2_64 = self.b.binary(BinaryOp::Ushr, eh, shift57);
                        let eh2 = self.b.cast(CastOp::Trunc, Type::I8, eh2_64);
                        let (new_idx, _) = self.emit_probe_empty_or_deleted(new_ctrl, new_mask, eh);
                        self.emit_set_ctrl(new_ctrl, new_mask, new_idx, eh2);
                        if hm.kv_size > 0 {
                            let new_bptr = self.emit_bucket_ptr(new_ctrl, new_idx, hm.kv_size);
                            let sz_v = self.b.iconst(Type::I64, hm.kv_size as u128);
                            self.b.memcpy(new_bptr, old_bptr, sz_v);
                        }
                        let cur_ng = self.b.use_var(new_growth_var);
                        let dec_ng = self.b.binary(BinaryOp::Isub, cur_ng, one64);
                        self.b.def_var(new_growth_var, dec_ng);
                        self.b.jump(rehash_step, &[]);
                        self.b.switch_to_block(rehash_step);
                        let cur_oi = self.b.use_var(oi_var);
                        let next_oi = self.b.binary(BinaryOp::Iadd, cur_oi, one64);
                        self.b.def_var(oi_var, next_oi);
                        self.b.jump(rehash_hdr, &[]);
                        self.b.switch_to_block(rehash_free);
                        let table_align = hm.kv_align.max(16);
                        let (old_ctrl_off, old_alloc_size) = self.emit_raw_table_sizes(old_n, hm.kv_size, table_align);
                        let old_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, old_ctrl_off);
                        let old_base = self.b.binary(BinaryOp::Isub, old_ctrl, old_off_p);
                        let align_v = self.b.iconst(Type::I64, table_align as u128);
                        self.b.call(dealloc_fn, &[old_base, old_alloc_size, align_v], &[]);
                        self.b.jump(commit_grow_bb, &[]);

                        self.b.switch_to_block(commit_grow_bb);
                        let final_ng = self.b.use_var(new_growth_var);
                        self.b.store(MemFlags::aligned(8), new_ctrl, map_ptr, hm.ctrl_off as i32);
                        self.b.store(MemFlags::aligned(8), new_mask, map_ptr, hm.mask_off as i32);
                        self.b.store(MemFlags::aligned(8), final_ng, map_ptr, hm.growth_off as i32);
                        self.b.jump(place_bb, &[]);

                        self.b.switch_to_block(place_bb);
                        let cur_ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, hm.ctrl_off as i32);
                        let cur_mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.mask_off as i32);
                        let (ins_idx, old_slot_tag) = self.emit_probe_empty_or_deleted(cur_ctrl, cur_mask, hash);
                        let shift57 = self.b.iconst(Type::I64, 57);
                        let h2_64 = self.b.binary(BinaryOp::Ushr, hash, shift57);
                        let h2 = self.b.cast(CastOp::Trunc, Type::I8, h2_64);
                        self.emit_set_ctrl(cur_ctrl, cur_mask, ins_idx, h2);
                        let empty_tag = self.b.iconst(Type::I8, 0xff);
                        let was_empty = self.b.icmp(IntCC::Eq, old_slot_tag, empty_tag);
                        let cur_g = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.growth_off as i32);
                        let dec_g = self.b.binary(BinaryOp::Isub, cur_g, one64);
                        let next_g = self.b.select(was_empty, dec_g, cur_g);
                        self.b.store(MemFlags::aligned(8), next_g, map_ptr, hm.growth_off as i32);
                        let ins_bptr = self.emit_bucket_ptr(cur_ctrl, ins_idx, hm.kv_size);
                        if k_lay.size > 0 {
                            let dst_k = self.ptr_add(ins_bptr, hm.k_off);
                            let ksz = self.b.iconst(Type::I64, k_lay.size as u128);
                            self.b.memcpy(dst_k, k_slot, ksz);
                        }
                        let dst_v = self.ptr_add(ins_bptr, hm.v_off);
                        self.store(Place::Mem(dst_v, None), values[2].0, hm.v_ty)?;
                        let items = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.items_off as i32);
                        let next_items = self.b.binary(BinaryOp::Iadd, items, one64);
                        self.b.store(MemFlags::aligned(8), next_items, map_ptr, hm.items_off as i32);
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
                    "remove" if values.len() == 2 => {
                        if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(ret_ty))
                        {
                            return Ok(None);
                        }
                        let opt_def = self.world.tys.a(ret_ty);
                        let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
                            return Ok(None);
                        };
                        let Some(none_v) = self.adt_variant_by_name(opt_def, "None") else {
                            return Ok(None);
                        };
                        let hb_addr = self.ptr_add(map_ptr, hm.hb_off);
                        let Some(hash) = self.emit_compute_hash(hb_addr, hm.s_ty, values[1].0, values[1].1, expr)? else {
                            return Ok(None);
                        };
                        let ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, hm.ctrl_off as i32);
                        let mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.mask_off as i32);
                        let Some((found, idx, bptr)) = self.emit_probe_find(ctrl, mask, hash, &hm, values[1].0, values[1].1, expr)? else {
                            return Ok(None);
                        };
                        let dest = self.dest(ret_ty)?;
                        let hit_bb = self.b.create_block();
                        let miss_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        self.b.brif(found, hit_bb, &[], miss_bb, &[]);
                        self.b.switch_to_block(hit_bb);
                        let del_tag = self.b.iconst(Type::I8, 0x80);
                        self.emit_set_ctrl(ctrl, mask, idx, del_tag);
                        let items = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.items_off as i32);
                        let one64 = self.b.iconst(Type::I64, 1);
                        let next_items = self.b.binary(BinaryOp::Isub, items, one64);
                        self.b.store(MemFlags::aligned(8), next_items, map_ptr, hm.items_off as i32);
                        let v_ptr = self.ptr_add(bptr, hm.v_off);
                        let old_v = self.read(Place::Mem(v_ptr, None), hm.v_ty)?;
                        if self.needs_drop(hm.k_ty)? {
                            let k_ptr = self.ptr_add(bptr, hm.k_off);
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(k_ptr, hm.k_ty, pad)?;
                        }
                        if !self.dead() {
                            let sv = self.construct(ret_ty, some_v, &[old_v])?;
                            if let Some(d) = dest {
                                self.store(d, sv, ret_ty)?;
                            }
                            self.b.jump(done_bb, &[]);
                        }
                        self.b.switch_to_block(miss_bb);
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
                    "reserve" | "reserve_exact" if values.len() == 2 && values[1].1 == Tys::USIZE && ret_ty == Tys::UNIT => {
                        let Some(alloc_fn) = self.alloc_import("__rust_alloc") else {
                            return Ok(None);
                        };
                        let Some(dealloc_fn) = self.alloc_import("__rust_dealloc") else {
                            return Ok(None);
                        };
                        let additional = self.scalar(values[1].0, Tys::USIZE)?;
                        if self
                            .emit_hashmap_reserve_for(map_ptr, &hm, additional, alloc_fn, dealloc_fn, expr)?
                            .is_none()
                        {
                            return Ok(None);
                        }
                        return Ok(Some(V::Zst));
                    }
                    "clear" if values.len() == 1 && ret_ty == Tys::UNIT => {
                        let mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.mask_off as i32);
                        let zero64 = self.b.iconst(Type::I64, 0);
                        let one64 = self.b.iconst(Type::I64, 1);
                        let has_tbl = self.b.icmp(IntCC::Ne, mask, zero64);
                        let clear_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        self.b.brif(has_tbl, clear_bb, &[], done_bb, &[]);
                        self.b.switch_to_block(clear_bb);
                        let ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, hm.ctrl_off as i32);
                        let n = self.b.binary(BinaryOp::Iadd, mask, one64);
                        if self.needs_drop(hm.kv_ty)? {
                            let idx_var = self.b.declare_var(Type::I64);
                            self.b.def_var(idx_var, zero64);
                            let hdr = self.b.create_block();
                            let body = self.b.create_block();
                            let drop_bb = self.b.create_block();
                            let step = self.b.create_block();
                            let after = self.b.create_block();
                            self.b.jump(hdr, &[]);
                            self.b.switch_to_block(hdr);
                            let i = self.b.use_var(idx_var);
                            let more = self.b.icmp(IntCC::Ult, i, n);
                            self.b.brif(more, body, &[], after, &[]);
                            self.b.switch_to_block(body);
                            let i_p = self.b.cast(CastOp::Bitcast, Type::Ptr, i);
                            let tp = self.b.binary(BinaryOp::Iadd, ctrl, i_p);
                            let tag = self.b.load(Type::I8, MemFlags::aligned(1), tp, 0);
                            let zero8 = self.b.iconst(Type::I8, 0);
                            let is_full = self.b.icmp(IntCC::Sge, tag, zero8);
                            self.b.brif(is_full, drop_bb, &[], step, &[]);
                            self.b.switch_to_block(drop_bb);
                            let bp = self.emit_bucket_ptr(ctrl, i, hm.kv_size);
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(bp, hm.kv_ty, pad)?;
                            if !self.dead() {
                                self.b.jump(step, &[]);
                            }
                            self.b.switch_to_block(step);
                            let cur_i = self.b.use_var(idx_var);
                            let next_i = self.b.binary(BinaryOp::Iadd, cur_i, one64);
                            self.b.def_var(idx_var, next_i);
                            self.b.jump(hdr, &[]);
                            self.b.switch_to_block(after);
                        }
                        let sixteen = self.b.iconst(Type::I64, 16);
                        let ctrl_bytes = self.b.binary(BinaryOp::Iadd, n, sixteen);
                        let empty_b = self.b.iconst(Type::I8, 0xff);
                        self.b.memset(ctrl, empty_b, ctrl_bytes);
                        let growth = self.emit_bucket_mask_to_capacity(mask);
                        self.b.store(MemFlags::aligned(8), growth, map_ptr, hm.growth_off as i32);
                        self.b.store(MemFlags::aligned(8), zero64, map_ptr, hm.items_off as i32);
                        self.b.jump(done_bb, &[]);
                        self.b.switch_to_block(done_bb);
                        return Ok(Some(V::Zst));
                    }
                    "entry" if values.len() == 2 && values[1].1 == hm.k_ty => {
                        if self.world.tys.kind(ret_ty) != K::Adt
                            || self.world.path(self.world.tys.a(ret_ty)) != "std::collections::hash::map::Entry"
                        {
                            return Ok(None);
                        }
                        let Some(alloc_fn) = self.alloc_import("__rust_alloc") else {
                            return Ok(None);
                        };
                        let Some(dealloc_fn) = self.alloc_import("__rust_dealloc") else {
                            return Ok(None);
                        };
                        let entry_def = self.world.tys.a(ret_ty);
                        let Some(occ_v) = self.adt_variant_by_name(entry_def, "Occupied") else {
                            return Ok(None);
                        };
                        let Some(vac_v) = self.adt_variant_by_name(entry_def, "Vacant") else {
                            return Ok(None);
                        };
                        let (_, occ_ftys) = self.field_layout(ret_ty, occ_v)?;
                        let (_, vac_ftys) = self.field_layout(ret_ty, vac_v)?;
                        if occ_ftys.len() != 1 || vac_ftys.len() != 1 {
                            return Ok(None);
                        }
                        let occ_ty = occ_ftys[0];
                        let vac_ty = vac_ftys[0];
                        let Some(ol) = self.hashmap_occupied_layout(occ_ty)? else {
                            return Ok(None);
                        };
                        let Some(vl) = self.hashmap_vacant_layout(vac_ty)? else {
                            return Ok(None);
                        };
                        let k_lay = self.lay(hm.k_ty)?;
                        let k_slot = self.slot(k_lay.size.max(1), k_lay.align)?;
                        self.store(Place::Mem(k_slot, None), values[1].0, hm.k_ty)?;
                        let k_ref_ty = self.world.tys.reference(hm.k_ty, false);
                        let hb_addr = self.ptr_add(map_ptr, hm.hb_off);
                        let Some(hash) = self.emit_compute_hash(hb_addr, hm.s_ty, V::Scalar(k_slot), k_ref_ty, expr)? else {
                            return Ok(None);
                        };
                        let ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, hm.ctrl_off as i32);
                        let mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.mask_off as i32);
                        let Some((found, idx, bptr)) = self.emit_probe_find(ctrl, mask, hash, &hm, V::Scalar(k_slot), k_ref_ty, expr)?
                        else {
                            return Ok(None);
                        };
                        let table_ptr = self.ptr_add(map_ptr, hm.tbl_off);
                        let dest = self.dest(ret_ty)?;
                        let occ_bb = self.b.create_block();
                        let vac_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        self.b.brif(found, occ_bb, &[], vac_bb, &[]);

                        self.b.switch_to_block(occ_bb);
                        if self.needs_drop(hm.k_ty)? {
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(k_slot, hm.k_ty, pad)?;
                        }
                        if !self.dead() {
                            let occ_lay = self.lay(occ_ty)?;
                            let occ_slot = self.slot(occ_lay.size.max(1), occ_lay.align)?;
                            let elem_raw = if hm.kv_size == 0 {
                                let one64 = self.b.iconst(Type::I64, 1);
                                let idx1 = self.b.binary(BinaryOp::Iadd, idx, one64);
                                self.b.cast(CastOp::Bitcast, Type::Ptr, idx1)
                            } else {
                                let sz_p = self.b.iconst(Type::Ptr, hm.kv_size as u128);
                                self.b.binary(BinaryOp::Iadd, bptr, sz_p)
                            };
                            self.b.store(MemFlags::aligned(8), elem_raw, occ_slot, ol.elem_ptr_off as i32);
                            self.b.store(MemFlags::aligned(8), table_ptr, occ_slot, ol.table_off as i32);
                            let occ_val = self.canonical_owned(occ_slot, occ_ty)?;
                            let ev = self.construct(ret_ty, occ_v, &[occ_val])?;
                            if let Some(d) = dest {
                                self.store(d, ev, ret_ty)?;
                            }
                            self.b.jump(done_bb, &[]);
                        }

                        self.b.switch_to_block(vac_bb);
                        if self
                            .emit_hashmap_grow_if_needed(map_ptr, &hm, alloc_fn, dealloc_fn, expr)?
                            .is_none()
                        {
                            return Ok(None);
                        }
                        let vac_lay = self.lay(vac_ty)?;
                        let vac_slot = self.slot(vac_lay.size.max(1), vac_lay.align)?;
                        self.b.store(MemFlags::aligned(8), hash, vac_slot, vl.hash_off as i32);
                        if k_lay.size > 0 {
                            let dst_k = self.ptr_add(vac_slot, vl.key_off);
                            let ksz = self.b.iconst(Type::I64, k_lay.size as u128);
                            self.b.memcpy(dst_k, k_slot, ksz);
                        }
                        self.b.store(MemFlags::aligned(8), table_ptr, vac_slot, vl.table_off as i32);
                        let vac_val = self.canonical_owned(vac_slot, vac_ty)?;
                        let ev = self.construct(ret_ty, vac_v, &[vac_val])?;
                        if let Some(d) = dest {
                            self.store(d, ev, ret_ty)?;
                        }
                        self.b.jump(done_bb, &[]);

                        self.b.switch_to_block(done_bb);
                        return match dest {
                            Some(d) => self.read(d, ret_ty).map(Some),
                            None => Ok(Some(V::Zst)),
                        };
                    }
                    _ => {}
                }
            }
        }
        if rk == K::Adt {
            let adt = self.world.tys.a(recv_ty);
            let ap = self.world.path(adt);
            if ap == "std::collections::hash::map::Entry" {
                let Some(occ_v) = self.adt_variant_by_name(adt, "Occupied") else {
                    return Ok(None);
                };
                let Some(vac_v) = self.adt_variant_by_name(adt, "Vacant") else {
                    return Ok(None);
                };
                let (_, occ_ftys) = self.field_layout(recv_ty, occ_v)?;
                let (_, vac_ftys) = self.field_layout(recv_ty, vac_v)?;
                if occ_ftys.len() == 1
                    && vac_ftys.len() == 1
                    && let Some(ol) = self.hashmap_occupied_layout(occ_ftys[0])?
                    && let Some(vl) = self.hashmap_vacant_layout(vac_ftys[0])?
                {
                    if name == "or_insert" && values.len() == 2 && values[1].1 == vl.v_ty {
                        let e_place = self.spill(values[0].0, recv_ty)?;
                        let is_occ = self.variant_test(e_place, recv_ty, occ_v)?;
                        let occ_bb = self.b.create_block();
                        let vac_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        let out_var = self.b.declare_var(Type::Ptr);
                        if let Some(c) = is_occ {
                            self.b.brif(c, occ_bb, &[], vac_bb, &[]);
                        } else {
                            self.b.jump(occ_bb, &[]);
                        }
                        self.b.switch_to_block(occ_bb);
                        let op = self.project_field_any(e_place, recv_ty, occ_v, 0, expr)?;
                        let oaddr = self.place_addr(op, occ_ftys[0], expr)?;
                        let bptr = self.emit_occupied_bucket_ptr(oaddr, &ol);
                        let vptr = self.ptr_add(bptr, ol.v_off);
                        if self.needs_drop(vl.v_ty)? {
                            let d_place = self.spill(values[1].0, vl.v_ty)?;
                            let d_addr = self.place_addr(d_place, vl.v_ty, expr)?;
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(d_addr, vl.v_ty, pad)?;
                        }
                        if !self.dead() {
                            self.b.def_var(out_var, vptr);
                            self.b.jump(done_bb, &[]);
                        }
                        self.b.switch_to_block(vac_bb);
                        let vp = self.project_field_any(e_place, recv_ty, vac_v, 0, expr)?;
                        let vaddr = self.place_addr(vp, vac_ftys[0], expr)?;
                        let hash = self.b.load(Type::I64, MemFlags::aligned(8), vaddr, vl.hash_off as i32);
                        let k_addr = self.ptr_add(vaddr, vl.key_off);
                        let table_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vaddr, vl.table_off as i32);
                        let ins_vptr = self.emit_raw_table_insert_vacant(table_ptr, &vl, hash, k_addr, values[1].0)?;
                        self.b.def_var(out_var, ins_vptr);
                        self.b.jump(done_bb, &[]);
                        self.b.switch_to_block(done_bb);
                        return Ok(Some(V::Scalar(self.b.use_var(out_var))));
                    }
                    if name == "or_default"
                        && values.len() == 1
                        && let Some(default_trait) = self.world.path_def("core::default::Default")
                        && let Some(default_method) = self.world.trait_method(default_trait, "default")
                    {
                        let e_place = self.spill(values[0].0, recv_ty)?;
                        let is_occ = self.variant_test(e_place, recv_ty, occ_v)?;
                        let occ_bb = self.b.create_block();
                        let vac_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        let out_var = self.b.declare_var(Type::Ptr);
                        if let Some(c) = is_occ {
                            self.b.brif(c, occ_bb, &[], vac_bb, &[]);
                        } else {
                            self.b.jump(occ_bb, &[]);
                        }
                        self.b.switch_to_block(occ_bb);
                        let op = self.project_field_any(e_place, recv_ty, occ_v, 0, expr)?;
                        let oaddr = self.place_addr(op, occ_ftys[0], expr)?;
                        let bptr = self.emit_occupied_bucket_ptr(oaddr, &ol);
                        let vptr = self.ptr_add(bptr, ol.v_off);
                        self.b.def_var(out_var, vptr);
                        self.b.jump(done_bb, &[]);
                        self.b.switch_to_block(vac_bb);
                        let def_v = self.lower_default_value(vl.v_ty, default_method, expr)?;
                        if !self.dead() {
                            let vp = self.project_field_any(e_place, recv_ty, vac_v, 0, expr)?;
                            let vaddr = self.place_addr(vp, vac_ftys[0], expr)?;
                            let hash = self.b.load(Type::I64, MemFlags::aligned(8), vaddr, vl.hash_off as i32);
                            let k_addr = self.ptr_add(vaddr, vl.key_off);
                            let table_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vaddr, vl.table_off as i32);
                            let ins_vptr = self.emit_raw_table_insert_vacant(table_ptr, &vl, hash, k_addr, def_v)?;
                            self.b.def_var(out_var, ins_vptr);
                            self.b.jump(done_bb, &[]);
                        }
                        self.b.switch_to_block(done_bb);
                        return Ok(Some(V::Scalar(self.b.use_var(out_var))));
                    }
                }
            }
            if let Some(vl) = self.hashmap_vacant_layout(recv_ty)? {
                if name == "insert" && values.len() == 2 && values[1].1 == vl.v_ty {
                    let vp = self.spill(values[0].0, recv_ty)?;
                    let vaddr = self.place_addr(vp, recv_ty, expr)?;
                    let hash = self.b.load(Type::I64, MemFlags::aligned(8), vaddr, vl.hash_off as i32);
                    let k_addr = self.ptr_add(vaddr, vl.key_off);
                    let table_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vaddr, vl.table_off as i32);
                    let ins_vptr = self.emit_raw_table_insert_vacant(table_ptr, &vl, hash, k_addr, values[1].0)?;
                    return Ok(Some(V::Scalar(ins_vptr)));
                }
                if name == "into_key" && values.len() == 1 && ret_ty == vl.k_ty {
                    let vp = self.spill(values[0].0, recv_ty)?;
                    let vaddr = self.place_addr(vp, recv_ty, expr)?;
                    let k_addr = self.ptr_add(vaddr, vl.key_off);
                    return self.read(Place::Mem(k_addr, None), vl.k_ty).map(Some);
                }
            }
            if let Some(ol) = self.hashmap_occupied_layout(recv_ty)? {
                if name == "into_mut" && values.len() == 1 {
                    let op = self.spill(values[0].0, recv_ty)?;
                    let oaddr = self.place_addr(op, recv_ty, expr)?;
                    let bptr = self.emit_occupied_bucket_ptr(oaddr, &ol);
                    return Ok(Some(V::Scalar(self.ptr_add(bptr, ol.v_off))));
                }
            }
        }
        if rk.is_ref() {
            let inner = self.world.tys.inner(recv_ty);
            if let Some(ol) = self.hashmap_occupied_layout(inner)? {
                let oaddr = self.scalar(values[0].0, recv_ty)?;
                match name.as_str() {
                    "get" | "get_mut" if values.len() == 1 => {
                        let bptr = self.emit_occupied_bucket_ptr(oaddr, &ol);
                        return Ok(Some(V::Scalar(self.ptr_add(bptr, ol.v_off))));
                    }
                    "key" if values.len() == 1 => {
                        let bptr = self.emit_occupied_bucket_ptr(oaddr, &ol);
                        return Ok(Some(V::Scalar(self.ptr_add(bptr, ol.k_off))));
                    }
                    "insert" if values.len() == 2 && values[1].1 == ol.v_ty && ret_ty == ol.v_ty => {
                        let bptr = self.emit_occupied_bucket_ptr(oaddr, &ol);
                        let vptr = self.ptr_add(bptr, ol.v_off);
                        let old_v = self.read(Place::Mem(vptr, None), ol.v_ty)?;
                        self.store(Place::Mem(vptr, None), values[1].0, ol.v_ty)?;
                        return Ok(Some(old_v));
                    }
                    _ => {}
                }
            }
            if let Some(vl) = self.hashmap_vacant_layout(inner)?
                && name == "key"
                && values.len() == 1
            {
                let vaddr = self.scalar(values[0].0, recv_ty)?;
                return Ok(Some(V::Scalar(self.ptr_add(vaddr, vl.key_off))));
            }
        }
        Ok(None)
    }
}
