use super::stdlib::DropState;
use super::{Lower, Place, V};
use crate::R;
use crate::ty::{K, Ty, Tys};
use crate::world::NONE;
use nanorust_ir::{AbiParam, CallConv, FunctionBuilder, Linkage, Signature, Visibility};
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

    fn hash_set_layout(&mut self, ty: Ty) -> R<Option<HashMapLayout>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let def = self.world.tys.a(ty);
        let p = self.world.path(def);
        let (base_off, hb_map_ty) = if p == "std::collections::hash::set::HashSet" {
            let Some((b_off, hb_set_ty)) = self.field_offset_by_name(ty, "base")? else {
                return Ok(None);
            };
            let Some((m_off, m_ty)) = self.field_offset_by_name(hb_set_ty, "map")? else {
                return Ok(None);
            };
            (b_off + m_off, m_ty)
        } else if p == "hashbrown::set::HashSet" || p == "hashbrown::hash_set::HashSet" {
            let Some((m_off, m_ty)) = self.field_offset_by_name(ty, "map")? else {
                return Ok(None);
            };
            (m_off, m_ty)
        } else {
            return Ok(None);
        };
        let args = self.world.tys.args_of(ty).to_vec();
        if args.len() < 2 {
            return Ok(None);
        }
        let k_ty = args[0];
        let s_ty = args[1];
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
            v_ty: Tys::UNIT,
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
        if self.in_unwind_cleanup {
            return Ok(self.b.iconst(Type::I8, 1));
        }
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

    #[inline(never)]
    pub(super) fn try_drop_sync_or_map(&mut self, addr: Value, ty: Ty, def: u32, state: &mut DropState) -> R<bool> {
        let p = self.world.path(def);
        if matches!(p.as_str(), "alloc::rcs::arc::Arc" | "alloc::sync::Arc") {
            return self.try_drop_arc(addr, ty, state);
        }
        if p == "alloc::ffi::c_str::CString" {
            if let Some((in_off, in_ty)) = self.field_offset_by_name(ty, "inner")? {
                let in_ptr = self.ptr_add(addr, in_off);
                let data_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), in_ptr, 0);
                let len = self.b.load(Type::I64, MemFlags::aligned(8), in_ptr, 8);
                let zero64 = self.b.iconst(Type::I64, 0);
                let non_empty = self.b.icmp(IntCC::Ne, len, zero64);
                let z_bb = self.b.create_block();
                let drop_bb = self.b.create_block();
                self.b.brif(non_empty, z_bb, &[], drop_bb, &[]);
                self.b.switch_to_block(z_bb);
                let zero8 = self.b.iconst(Type::I8, 0);
                self.b.store(MemFlags::aligned(1), zero8, data_ptr, 0);
                self.b.jump(drop_bb, &[]);
                self.b.switch_to_block(drop_bb);
                state.depth += 1;
                self.drop_glue_depth(in_ptr, in_ty, state)?;
                state.depth -= 1;
                return Ok(true);
            }
        }
        if matches!(
            p.as_str(),
            "core::io::error::repr::Repr" | "core::io::error::repr_bitpacked::Repr" | "std::io::error::repr_bitpacked::Repr"
        ) {
            let bits = self.b.load(Type::I64, MemFlags::aligned(8), addr, 0);
            let three64 = self.b.iconst(Type::I64, 3);
            let one64 = self.b.iconst(Type::I64, 1);
            let tag = self.b.binary(BinaryOp::Band, bits, three64);
            let is_custom = self.b.icmp(IntCC::Eq, tag, one64);
            let custom_bb = self.b.create_block();
            let done_bb = self.b.create_block();
            self.b.brif(is_custom, custom_bb, &[], done_bb, &[]);
            self.b.switch_to_block(custom_bb);
            self.b.set_cold(custom_bb);
            if let Some(custom_def) = self
                .world
                .path_def("core::io::error::Custom")
                .or_else(|| self.world.path_def("std::io::error::Custom"))
            {
                let custom_ty = self.world.tys.adt(custom_def, &[]);
                let clay = self.lay(custom_ty)?;
                let raw_i = self.b.binary(BinaryOp::Isub, bits, one64);
                let cptr = self.b.cast(CastOp::Bitcast, Type::Ptr, raw_i);
                if self.needs_drop(custom_ty)? {
                    state.depth += 1;
                    self.drop_glue_depth(cptr, custom_ty, state)?;
                    state.depth -= 1;
                }
                if !self.dead()
                    && clay.size > 0
                    && let Some(dealloc_fn) = self.alloc_import("__rust_dealloc")
                {
                    let sz = self.b.iconst(Type::I64, clay.size as u128);
                    let al = self.b.iconst(Type::I64, clay.align.max(1) as u128);
                    self.b.call(dealloc_fn, &[cptr, sz, al], &[]);
                }
            }
            if !self.dead() {
                self.b.jump(done_bb, &[]);
            }
            self.b.switch_to_block(done_bb);
            return Ok(true);
        }
        if p == "std::thread::lifecycle::Packet" {
            return self.try_drop_thread_packet(addr, ty, state);
        }
        if p == "std::sync::once_lock::OnceLock" {
            let args = self.world.tys.args_of(ty).to_vec();
            if args.len() == 1 {
                let elem_ty = args[0];
                if !self.needs_drop(elem_ty)? {
                    return Ok(true);
                }
                if let Some((once_off, once_ty)) = self.field_offset_by_name(ty, "once")?
                    && let Some((val_off, _)) = self.field_offset_by_name(ty, "value")?
                    && let Some((once_in_rel, once_in_ty)) = self.field_offset_by_name(once_ty, "inner")?
                    && let Some((sq_rel, _)) = self.field_offset_by_name(once_in_ty, "state_and_queued")?
                {
                    let state_ptr = self.ptr_add(addr, once_off + once_in_rel + sq_rel);
                    let st = self.b.load(Type::I32, MemFlags::aligned(4), state_ptr, 0);
                    let zero32 = self.b.iconst(Type::I32, 0);
                    let is_init = self.b.icmp(IntCC::Eq, st, zero32);
                    let drop_bb = self.b.create_block();
                    let done_bb = self.b.create_block();
                    self.b.brif(is_init, drop_bb, &[], done_bb, &[]);
                    self.b.switch_to_block(drop_bb);
                    let val_ptr = self.ptr_add(addr, val_off);
                    state.depth += 1;
                    self.drop_glue_depth(val_ptr, elem_ty, state)?;
                    state.depth -= 1;
                    if !self.dead() {
                        self.b.jump(done_bb, &[]);
                    }
                    self.b.switch_to_block(done_bb);
                    return Ok(true);
                }
            }
        }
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
        if ik == K::Adt && self.world.path(self.world.tys.a(inner)) == "core::mem::Discriminant" {
            let dlay = self.lay(inner)?;
            if dlay.size == 0 {
                return Ok(true);
            }
            let (_, ftys) = self.field_layout(inner, NONE)?;
            let discr_ty = if ftys.len() == 1 && self.world.tys.kind(ftys[0]).is_int() {
                ftys[0]
            } else if let crate::world::Repr::Scalar(sc) = dlay.repr {
                match (sc.prim, sc.signed) {
                    (crate::world::Prim::I8, true) => Tys::prim(K::I8),
                    (crate::world::Prim::I8, false) => Tys::prim(K::U8),
                    (crate::world::Prim::I16, true) => Tys::prim(K::I16),
                    (crate::world::Prim::I16, false) => Tys::prim(K::U16),
                    (crate::world::Prim::I32, true) => Tys::prim(K::I32),
                    (crate::world::Prim::I32, false) => Tys::prim(K::U32),
                    (crate::world::Prim::I64, true) => Tys::prim(K::I64),
                    (crate::world::Prim::I64, false) => Tys::prim(K::U64),
                    (crate::world::Prim::I128, true) => Tys::prim(K::I128),
                    (crate::world::Prim::I128, false) => Tys::prim(K::U128),
                    _ => return Ok(false),
                }
            } else {
                return Ok(false);
            };
            let p = self.scalar(val, ty)?;
            let dv = self.read(Place::Mem(p, None), discr_ty)?;
            return self.emit_hasher_write_int(h_slot, h_ty, dv, discr_ty, expr);
        }
        if ik == K::Adt
            && self.world.path(self.world.tys.a(inner)) == "alloc::borrow::Cow"
            && let Some((sptr, slen, elem_ty)) = self.extract_slice_pair(val, ty, inner)?
        {
            let args = self.world.tys.args_of(inner);
            let cow_b = args.iter().copied().find(|&a| self.world.tys.kind(a) != K::Region);
            if cow_b == Some(Tys::STR) {
                if !self.emit_hasher_write_bytes(h_slot, h_ty, sptr, slen, expr)? {
                    return Ok(false);
                }
                let sep = self.b.iconst(Type::I8, 0xff);
                return self.emit_hasher_write_int(h_slot, h_ty, V::Scalar(sep), Tys::U8, expr);
            }
            let slice_ty = self.world.tys.slice(elem_ty);
            let slice_ref = self.world.tys.reference(slice_ty, false);
            return self.emit_hash_value(V::Pair(sptr, slen), slice_ref, h_slot, h_ty, expr);
        }
        if ik == K::Array {
            let elem_ty = self.world.tys.inner(inner);
            let n = self.world.tys.b(inner) as u64;
            let p = self.scalar(val, ty)?;
            let slen = self.b.iconst(Type::I64, n as u128);
            let slice_ty = self.world.tys.slice(elem_ty);
            let slice_ref = self.world.tys.reference(slice_ty, false);
            return self.emit_hash_value(V::Pair(p, slen), slice_ref, h_slot, h_ty, expr);
        }
        if ik == K::Slice {
            let elem_ty = self.world.tys.inner(inner);
            let elem_lay = self.lay(elem_ty)?;
            let (sptr, slen) = self.pair(val, ty)?;
            if !self.emit_hasher_write_int(h_slot, h_ty, V::Scalar(slen), Tys::USIZE, expr)? {
                return Ok(false);
            }
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let es64 = self.b.iconst(Type::I64, elem_lay.size as u128);
            let idx_var = self.b.declare_var(Type::I64);
            self.b.def_var(idx_var, zero64);
            let hdr = self.b.create_block();
            let body = self.b.create_block();
            let done = self.b.create_block();
            self.b.jump(hdr, &[]);
            self.b.switch_to_block(hdr);
            let idx = self.b.use_var(idx_var);
            let more = self.b.icmp(IntCC::Ult, idx, slen);
            self.b.brif(more, body, &[], done, &[]);
            self.b.switch_to_block(body);
            let boff = self.b.binary(BinaryOp::Imul, idx, es64);
            let boff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, boff);
            let ep = self.b.binary(BinaryOp::Iadd, sptr, boff_p);
            let eref = self.world.tys.reference(elem_ty, false);
            if !self.emit_hash_value(V::Scalar(ep), eref, h_slot, h_ty, expr)? {
                return Ok(false);
            }
            let next_i = self.b.binary(BinaryOp::Iadd, idx, one64);
            self.b.def_var(idx_var, next_i);
            self.b.jump(hdr, &[]);
            self.b.switch_to_block(done);
            return Ok(true);
        }
        if ik == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(inner))
            && self.world.tys.args_of(inner).len() == 1
        {
            let elem_ty = self.world.tys.arg(inner, 0);
            let opt_def = self.world.tys.a(inner);
            if let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") {
                let p = self.scalar(val, ty)?;
                let place = Place::Mem(p, None);
                if let Some(is_some) = self.variant_test(place, inner, some_v)? {
                    let some_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join = self.b.create_block();
                    self.b.brif(is_some, some_bb, &[], none_bb, &[]);

                    self.b.switch_to_block(none_bb);
                    let d0 = self.b.iconst(Type::I64, 0);
                    if !self.emit_hasher_write_int(h_slot, h_ty, V::Scalar(d0), Tys::ISIZE, expr)? {
                        return Ok(false);
                    }
                    self.b.jump(join, &[]);

                    self.b.switch_to_block(some_bb);
                    let d1 = self.b.iconst(Type::I64, 1);
                    if !self.emit_hasher_write_int(h_slot, h_ty, V::Scalar(d1), Tys::ISIZE, expr)? {
                        return Ok(false);
                    }
                    let fp = self.project_field_any(place, inner, some_v, 0, expr)?;
                    let faddr = self.place_addr(fp, elem_ty, expr)?;
                    let fref = self.world.tys.reference(elem_ty, false);
                    if !self.emit_hash_value(V::Scalar(faddr), fref, h_slot, h_ty, expr)? {
                        return Ok(false);
                    }
                    self.b.jump(join, &[]);

                    self.b.switch_to_block(join);
                    return Ok(true);
                }
            }
        }
        if ik == K::Adt
            && self.world.prelude_def("Vec", true) == Some(self.world.tys.a(inner))
            && let Some((ptr_off, _, len_off, elem_ty)) = self.vec_field_offsets(inner)?
        {
            let p = self.scalar(val, ty)?;
            let sptr = self.b.load(Type::Ptr, MemFlags::aligned(8), p, ptr_off as i32);
            let slen = self.b.load(Type::I64, MemFlags::aligned(8), p, len_off as i32);
            let slice_ty = self.world.tys.slice(elem_ty);
            let slice_ref = self.world.tys.reference(slice_ty, false);
            return self.emit_hash_value(V::Pair(sptr, slen), slice_ref, h_slot, h_ty, expr);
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
        self.can_hash_inner_ty_depth(inner, h_ty, 0)
    }

    fn can_hash_inner_ty_depth(&mut self, mut inner: Ty, h_ty: Ty, depth: u32) -> R<bool> {
        if depth > 6 {
            return Ok(false);
        }
        while self.world.tys.kind(inner).is_ref() {
            inner = self.world.tys.inner(inner);
        }
        let ik = self.world.tys.kind(inner);
        if ik.is_int() || matches!(ik, K::Bool | K::Char | K::Str) {
            return Ok(true);
        }
        if ik == K::Slice || ik == K::Array {
            return self.can_hash_inner_ty_depth(self.world.tys.inner(inner), h_ty, depth + 1);
        }
        if ik == K::Adt && self.world.path(self.world.tys.a(inner)) == "core::mem::Discriminant" {
            return Ok(true);
        }
        if ik == K::Adt && self.world.path(self.world.tys.a(inner)) == "alloc::borrow::Cow" {
            let args = self.world.tys.args_of(inner);
            if let Some(b_ty) = args.iter().copied().find(|&a| self.world.tys.kind(a) != K::Region) {
                if b_ty == Tys::STR {
                    return Ok(true);
                }
                if self.world.tys.kind(b_ty) == K::Slice {
                    return self.can_hash_inner_ty_depth(self.world.tys.inner(b_ty), h_ty, depth + 1);
                }
            }
        }
        if ik == K::Adt
            && self.world.prelude_def("String", true) == Some(self.world.tys.a(inner))
            && self.vec_field_offsets(inner)?.is_some()
        {
            return Ok(true);
        }
        if ik == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(inner))
            && self.world.tys.args_of(inner).len() == 1
        {
            let elem_ty = self.world.tys.arg(inner, 0);
            return self.can_hash_inner_ty_depth(elem_ty, h_ty, depth + 1);
        }
        if ik == K::Adt
            && self.world.prelude_def("Vec", true) == Some(self.world.tys.a(inner))
            && let Some((_, _, _, elem_ty)) = self.vec_field_offsets(inner)?
        {
            return self.can_hash_inner_ty_depth(elem_ty, h_ty, depth + 1);
        }
        if ik == K::Tuple {
            let (_, ftys) = self.field_layout(inner, NONE)?;
            for fty in ftys {
                if !self.can_hash_inner_ty_depth(fty, h_ty, depth + 1)? {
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
        if k_ty == q_inner || (self.world.tys.kind(k_ty).is_ref() && self.world.tys.inner(k_ty) == q_inner) {
            return true;
        }
        if self.world.tys.kind(k_ty) == K::Adt
            && self.world.prelude_def("String", true) == Some(self.world.tys.a(k_ty))
            && self.world.tys.kind(q_inner) == K::Str
        {
            return true;
        }
        if self.world.tys.kind(k_ty) == K::Adt && self.world.path(self.world.tys.a(k_ty)) == "alloc::borrow::Cow" {
            let args = self.world.tys.args_of(k_ty);
            if let Some(b_ty) = args.iter().copied().find(|&a| self.world.tys.kind(a) != K::Region)
                && (b_ty == q_inner
                    || (b_ty == Tys::STR
                        && self.world.tys.kind(q_inner) == K::Adt
                        && self.world.prelude_def("String", true) == Some(self.world.tys.a(q_inner))))
            {
                return true;
            }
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
        if self.world.tys.kind(k_ty).is_ref() && self.world.tys.inner(k_ty) == q_inner {
            let kv = self.read(Place::Mem(k_ptr, None), k_ty)?;
            if let Some(eq_v) = self.try_inline_eq((kv, k_ty), (qv, qt), false, expr)? {
                return self.scalar(eq_v, Tys::BOOL).map(Some);
            }
            if let Some(peq) = self.world.lang_def("eq")
                && let Some(eq_m) = self.world.trait_method(peq, "eq")
            {
                let args = self.world.tys.tuple(&[q_inner, q_inner]);
                let abi = self.abi_for(eq_m, args, expr)?;
                let eq_v = self.call_args(&abi, &[(kv, k_ty), (qv, qt)], Tys::BOOL)?;
                return self.scalar(eq_v, Tys::BOOL).map(Some);
            }
            return Ok(None);
        }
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
        if self.world.tys.kind(k_ty) == K::Adt
            && self.world.path(self.world.tys.a(k_ty)) == "alloc::borrow::Cow"
            && let Some((sptr, slen, elem_ty)) = self.extract_slice_pair(V::Scalar(k_ptr), k_ref_ty, k_ty)?
        {
            let args = self.world.tys.args_of(k_ty);
            if let Some(b_ty) = args.iter().copied().find(|&a| self.world.tys.kind(a) != K::Region) {
                let b_ref_ty = if b_ty == Tys::STR {
                    self.world.tys.reference(Tys::STR, false)
                } else {
                    let st = self.world.tys.slice(elem_ty);
                    self.world.tys.reference(st, false)
                };
                if let Some(eq_v) = self.try_inline_eq((V::Pair(sptr, slen), b_ref_ty), (qv, qt), false, expr)? {
                    return self.scalar(eq_v, Tys::BOOL).map(Some);
                }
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
        let Some(hm) = self.hash_map_layout(ty)?.or(self.hash_set_layout(ty)?) else {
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
        if let Some((_, _, idx_off, len_off, a_ty, b_ty)) = self.zip_iter_offsets(inner)?
            && self.tra_iter_item_ty(a_ty)?.is_some()
            && self.tra_iter_item_ty(b_ty)?.is_some()
        {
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
        if name == "scope" && values.len() == 1 && self.world.path(def) == "std::thread::scoped::scope" {
            if let Some(v) = self.try_lower_thread_scope(values[0], ret_ty, expr)? {
                return Ok(Some(v));
            }
        }
        if name == "spawn"
            && values.len() == 1
            && matches!(
                self.world.path(def).as_str(),
                "std::thread::spawn" | "std::thread::functions::spawn"
            )
        {
            if let Some(v) = self.try_lower_thread_free_spawn(values[0], ret_ty, expr)? {
                return Ok(Some(v));
            }
        }
        if name == "new"
            && values.is_empty()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path(self.world.tys.a(ret_ty)) == "std::thread::builder::Builder"
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            if let Some((n_off, n_ty)) = self.field_offset_by_name(ret_ty, "name")?
                && let Some(nv) = self.adt_variant_by_name(self.world.tys.a(n_ty), "None")
            {
                let v = self.construct(n_ty, nv, &[])?;
                let dst = self.ptr_add(slot, n_off);
                self.store(Place::Mem(dst, None), v, n_ty)?;
            }
            if let Some((s_off, s_ty)) = self.field_offset_by_name(ret_ty, "stack_size")?
                && let Some(nv) = self.adt_variant_by_name(self.world.tys.a(s_ty), "None")
            {
                let v = self.construct(s_ty, nv, &[])?;
                let dst = self.ptr_add(slot, s_off);
                self.store(Place::Mem(dst, None), v, s_ty)?;
            }
            if let Some((nh_off, _)) = self.field_offset_by_name(ret_ty, "no_hooks")? {
                let z8 = self.b.iconst(Type::I8, 0);
                self.b.store(MemFlags::aligned(1), z8, slot, nh_off as i32);
            }
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "new"
            && values.is_empty()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path(self.world.tys.a(ret_ty)) == "std::sync::poison::condvar::Condvar"
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            let zero32 = self.b.iconst(Type::I32, 0);
            self.b.store(MemFlags::aligned(4), zero32, slot, 0);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "new"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path(self.world.tys.a(ret_ty)) == "core::sync::atomic::Atomic"
            && let Some(elem_ty) = self.world.tys.args_of(ret_ty).first().copied()
            && values[0].1 == elem_ty
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            self.store(Place::Mem(slot, None), values[0].0, elem_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "new"
            && values.is_empty()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path(self.world.tys.a(ret_ty)) == "std::sync::once_lock::OnceLock"
            && let Some((once_off, once_ty)) = self.field_offset_by_name(ret_ty, "once")?
            && let Some((once_in_rel, once_in_ty)) = self.field_offset_by_name(once_ty, "inner")?
            && let Some((sq_rel, _)) = self.field_offset_by_name(once_in_ty, "state_and_queued")?
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            let inc32 = self.b.iconst(Type::I32, 3);
            self.b
                .store(MemFlags::aligned(4), inc32, slot, (once_off + once_in_rel + sq_rel) as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "var_os"
            && values.len() == 1
            && self.world.path(def) == "std::env::var_os"
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty).len() == 1
        {
            if let Some(v) = self.try_lower_env_var_os(values[0], ret_ty, expr)? {
                return Ok(Some(v));
            }
        }
        if let Some(hm) = self.hash_map_layout(ret_ty)?.or(self.hash_set_layout(ret_ty)?) {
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

    pub(super) fn emit_is_utf8_char_boundary(&mut self, ptr: Value, len: Value, idx: Value) -> Value {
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

        if name == "into_inner"
            && values.len() == 1
            && rk == K::Adt
            && self.world.path(self.world.tys.a(recv_ty)) == "std::sync::once_lock::OnceLock"
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty).len() == 1
        {
            let opt_def = self.world.tys.a(ret_ty);
            let elem_ty = self.world.tys.arg(ret_ty, 0);
            if let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
                && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
                && let Some((once_off, once_ty)) = self.field_offset_by_name(recv_ty, "once")?
                && let Some((val_off, _)) = self.field_offset_by_name(recv_ty, "value")?
                && let Some((once_in_rel, once_in_ty)) = self.field_offset_by_name(once_ty, "inner")?
                && let Some((sq_rel, _)) = self.field_offset_by_name(once_in_ty, "state_and_queued")?
            {
                let place = self.spill(values[0].0, recv_ty)?;
                let self_ptr = self.place_addr(place, recv_ty, expr)?;
                let state_ptr = self.ptr_add(self_ptr, once_off + once_in_rel + sq_rel);
                let val_ptr = self.ptr_add(self_ptr, val_off);
                let st = self.b.atomic_load(Type::I32, AtomicOrdering::Acquire, state_ptr);
                let zero32 = self.b.iconst(Type::I32, 0);
                let is_done = self.b.icmp(IntCC::Eq, st, zero32);
                let dest = self.dest(ret_ty)?;
                let some_bb = self.b.create_block();
                let none_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(is_done, some_bb, &[], none_bb, &[]);
                self.b.switch_to_block(some_bb);
                let ev = self.read(Place::Mem(val_ptr, None), elem_ty)?;
                let sv = self.construct(ret_ty, some_v, &[ev])?;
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

        if name == "hash_one"
            && values.len() == 2
            && rk.is_ref()
            && ret_ty == Tys::prim(K::U64)
            && self.world.path(def) == "core::hash::BuildHasher::hash_one"
        {
            let s_ty = self.world.tys.inner(recv_ty);
            let x_ty = values[1].1;
            let x_ref_ty = self.world.tys.reference(x_ty, false);
            if self.can_compute_hash_ty(s_ty, x_ty)? {
                let hb_addr = self.scalar(values[0].0, recv_ty)?;
                let x_place = self.spill(values[1].0, x_ty)?;
                let x_addr = self.place_addr(x_place, x_ty, expr)?;
                if let Some(hv) = self.emit_compute_hash(hb_addr, s_ty, V::Scalar(x_addr), x_ref_ty, expr)? {
                    if self.needs_drop(x_ty)? {
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(x_addr, x_ty, pad)?;
                    }
                    return Ok(Some(V::Scalar(hv)));
                }
            }
        }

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
                || ((ik == K::Slice || ik == K::Array) && self.can_hash_inner_ty(self.world.tys.inner(inner), h_ty).unwrap_or(false))
                || (ik == K::Adt && self.world.prelude_def("String", true) == Some(self.world.tys.a(inner)))
                || (ik == K::Adt && self.world.path(self.world.tys.a(inner)) == "core::mem::Discriminant")
                || (ik == K::Adt
                    && self.world.path(self.world.tys.a(inner)) == "alloc::borrow::Cow"
                    && self.can_hash_inner_ty(inner, h_ty).unwrap_or(false))
                || (ik == K::Adt
                    && self.world.prelude_def("Option", true) == Some(self.world.tys.a(inner))
                    && self.world.tys.args_of(inner).len() == 1
                    && self.can_hash_inner_ty(self.world.tys.arg(inner, 0), h_ty).unwrap_or(false))
                || (ik == K::Adt
                    && self.world.prelude_def("Vec", true) == Some(self.world.tys.a(inner))
                    && !self.world.tys.args_of(inner).is_empty()
                    && self.can_hash_inner_ty(self.world.tys.arg(inner, 0), h_ty).unwrap_or(false))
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

        if values.len() == 1
            && name == "join"
            && rk == K::Adt
            && matches!(
                self.world.path(self.world.tys.a(recv_ty)).as_str(),
                "std::thread::scoped::ScopedJoinHandle" | "std::thread::join_handle::JoinHandle" | "std::thread::JoinHandle"
            )
        {
            if let Some(v) = self.try_lower_thread_join(values[0], ret_ty, expr)? {
                return Ok(Some(v));
            }
        }

        if values.len() == 2
            && name == "stack_size"
            && rk == K::Adt
            && self.world.path(self.world.tys.a(recv_ty)) == "std::thread::builder::Builder"
            && ret_ty == recv_ty
            && values[1].1 == Tys::USIZE
            && let Some((ss_off, ss_ty)) = self.field_offset_by_name(recv_ty, "stack_size")?
            && let Some(some_v) = self.adt_variant_by_name(self.world.tys.a(ss_ty), "Some")
        {
            let lay = self.lay(recv_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            self.store(Place::Mem(slot, None), values[0].0, recv_ty)?;
            let sv = self.construct(ss_ty, some_v, &[values[1].0])?;
            let dst = self.ptr_add(slot, ss_off);
            self.store(Place::Mem(dst, None), sv, ss_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if values.len() == 2
            && name == "spawn"
            && rk == K::Adt
            && self.world.path(self.world.tys.a(recv_ty)) == "std::thread::builder::Builder"
        {
            if let Some(v) = self.try_lower_builder_spawn(values[0], values[1], None, ret_ty, expr)? {
                return Ok(Some(v));
            }
        }

        if values.len() == 3
            && name == "spawn_scoped"
            && rk == K::Adt
            && self.world.path(self.world.tys.a(recv_ty)) == "std::thread::builder::Builder"
        {
            if let Some(v) = self.try_lower_builder_spawn(values[0], values[2], Some(values[1]), ret_ty, expr)? {
                return Ok(Some(v));
            }
        }

        if values.len() == 2
            && name == "spawn"
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path(self.world.tys.a(self.world.tys.inner(recv_ty))) == "std::thread::scoped::Scope"
        {
            if let Some(v) = self.try_lower_scope_spawn(values[0], values[1], ret_ty, expr)? {
                return Ok(Some(v));
            }
        }

        if values.len() == 1 && name == "into_inner" {
            if rk == K::Adt
                && self.world.path(self.world.tys.a(recv_ty)) == "std::sync::poison::PoisonError"
                && let Some((g_off, g_ty)) = self.field_offset_by_name(recv_ty, "data")?
                && g_ty == ret_ty
            {
                let p = self.spill(values[0].0, recv_ty)?;
                let addr = self.place_addr(p, recv_ty, expr)?;
                let g_ptr = self.ptr_add(addr, g_off);
                return self.read(Place::Mem(g_ptr, None), ret_ty).map(Some);
            }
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

            if values.len() == 1
                && name == "try_lock"
                && let Some(mx) = self.mutex_offsets(inner_ty)?
                && self.world.tys.kind(ret_ty) == K::Adt
                && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
                && self.world.tys.args_of(ret_ty).len() == 2
            {
                let res_def = self.world.tys.a(ret_ty);
                let guard_ty = self.world.tys.arg(ret_ty, 0);
                let err_ty = self.world.tys.arg(ret_ty, 1);
                if self.world.tys.kind(err_ty) == K::Adt
                    && self.world.path(self.world.tys.a(err_ty)) == "std::sync::poison::TryLockError"
                    && let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok")
                    && let Some(err_v) = self.adt_variant_by_name(res_def, "Err")
                    && let Some((g_lock_off, _)) = self.field_offset_by_name(guard_ty, "lock")?
                    && let Some((g_poison_off, _)) = self.field_offset_by_name(guard_ty, "poison")?
                {
                    let err_def = self.world.tys.a(err_ty);
                    self.world.load_adt(err_def);
                    if let Some(pois_v) = self.adt_variant_by_name(err_def, "Poisoned")
                        && let Some(wb_v) = self.adt_variant_by_name(err_def, "WouldBlock")
                    {
                        let (_, pois_ftys) = self.field_layout(err_ty, pois_v)?;
                        if pois_ftys.len() == 1
                            && let Some((pe_g_off, _)) = self.field_offset_by_name(pois_ftys[0], "data")?
                        {
                            let self_ptr = self.scalar(values[0].0, recv_ty)?;
                            let inner_ptr = self.ptr_add(self_ptr, mx.inner_off);
                            let futex_ptr = self.ptr_add(inner_ptr, mx.futex_field_off);
                            let zero32 = self.b.iconst(Type::I32, 0);
                            let one32 = self.b.iconst(Type::I32, 1);
                            let (_, ok) = self
                                .b
                                .atomic_cas(AtomicOrdering::Acquire, AtomicOrdering::Relaxed, futex_ptr, zero32, one32);
                            let dest = self.dest(ret_ty)?;
                            let acq_bb = self.b.create_block();
                            let wb_bb = self.b.create_block();
                            let ok_bb = self.b.create_block();
                            let pois_bb = self.b.create_block();
                            let join = self.b.create_block();
                            self.b.brif(ok, acq_bb, &[], wb_bb, &[]);

                            self.b.switch_to_block(wb_bb);
                            let wb_err = self.construct(err_ty, wb_v, &[])?;
                            let wb_res = self.construct(ret_ty, err_v, &[wb_err])?;
                            if let Some(d) = dest {
                                self.store(d, wb_res, ret_ty)?;
                            }
                            self.b.jump(join, &[]);

                            self.b.switch_to_block(acq_bb);
                            let panicking = self.emit_panicking_flag(expr)?;
                            let g_lay = self.lay(guard_ty)?;
                            let g_slot = self.slot(g_lay.size.max(1), g_lay.align)?;
                            self.b.store(MemFlags::aligned(8), self_ptr, g_slot, g_lock_off as i32);
                            self.b.store(MemFlags::aligned(1), panicking, g_slot, g_poison_off as i32);
                            let guard_val = self.canonical_owned(g_slot, guard_ty)?;
                            let p_ptr = self.ptr_add(self_ptr, mx.poison_off);
                            let poisoned = self.b.atomic_load(Type::I8, AtomicOrdering::Relaxed, p_ptr);
                            let zero8 = self.b.iconst(Type::I8, 0);
                            let is_p = self.b.icmp(IntCC::Ne, poisoned, zero8);
                            self.b.brif(is_p, pois_bb, &[], ok_bb, &[]);

                            self.b.switch_to_block(ok_bb);
                            let ok_res = self.construct(ret_ty, ok_v, &[guard_val])?;
                            if let Some(d) = dest {
                                self.store(d, ok_res, ret_ty)?;
                            }
                            self.b.jump(join, &[]);

                            self.b.switch_to_block(pois_bb);
                            let pe_ty = pois_ftys[0];
                            let pe_lay = self.lay(pe_ty)?;
                            let pe_slot = self.slot(pe_lay.size.max(1), pe_lay.align)?;
                            let pe_g = self.ptr_add(pe_slot, pe_g_off);
                            self.store(Place::Mem(pe_g, None), guard_val, guard_ty)?;
                            let pe_val = self.canonical_owned(pe_slot, pe_ty)?;
                            let p_err = self.construct(err_ty, pois_v, &[pe_val])?;
                            let p_res = self.construct(ret_ty, err_v, &[p_err])?;
                            if let Some(d) = dest {
                                self.store(d, p_res, ret_ty)?;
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

            if self.world.tys.kind(inner_ty) == K::Adt
                && self.world.path(self.world.tys.a(inner_ty)) == "core::sync::atomic::Atomic"
                && let Some(elem_ty) = self.world.tys.args_of(inner_ty).first().copied()
                && let Some(ir_ty) = self.atomic_ir_type(elem_ty)
            {
                let addr = self.scalar(values[0].0, recv_ty)?;
                match name.as_str() {
                    "load" if values.len() == 2 && ret_ty == elem_ty => {
                        let v = self.b.atomic_load(ir_ty, AtomicOrdering::SeqCst, addr);
                        return Ok(Some(V::Scalar(v)));
                    }
                    "store" if values.len() == 3 && values[1].1 == elem_ty && ret_ty == Tys::UNIT => {
                        let v = self.scalar(values[1].0, elem_ty)?;
                        self.b.atomic_store(AtomicOrdering::SeqCst, v, addr);
                        return Ok(Some(V::Zst));
                    }
                    "swap" | "fetch_add" | "fetch_sub" | "fetch_and" | "fetch_or" | "fetch_xor"
                        if values.len() == 3 && values[1].1 == elem_ty && ret_ty == elem_ty =>
                    {
                        let op = match name.as_str() {
                            "swap" => RmwOp::Xchg,
                            "fetch_add" => RmwOp::Add,
                            "fetch_sub" => RmwOp::Sub,
                            "fetch_and" => RmwOp::And,
                            "fetch_or" => RmwOp::Or,
                            "fetch_xor" => RmwOp::Xor,
                            _ => unreachable!(),
                        };
                        let v = self.scalar(values[1].0, elem_ty)?;
                        let old = self.b.atomic_rmw(op, AtomicOrdering::SeqCst, addr, v);
                        return Ok(Some(V::Scalar(old)));
                    }
                    _ => {}
                }
            }

            if values.len() == 1
                && matches!(name.as_str(), "notify_one" | "notify_all")
                && ret_ty == Tys::UNIT
                && self.world.tys.kind(inner_ty) == K::Adt
                && self.world.path(self.world.tys.a(inner_ty)) == "std::sync::poison::condvar::Condvar"
                && let Some((cv_in_off, cv_in_ty)) = self.field_offset_by_name(inner_ty, "inner")?
                && let Some((cv_f_off, _)) = self.field_offset_by_name(cv_in_ty, "futex")?
            {
                let cv_ptr = self.scalar(values[0].0, recv_ty)?;
                let futex_ptr = self.ptr_add(cv_ptr, cv_in_off + cv_f_off);
                let one32 = self.b.iconst(Type::I32, 1);
                let _ = self.b.atomic_rmw(RmwOp::Add, AtomicOrdering::Relaxed, futex_ptr, one32);
                let cnt = self.b.iconst(Type::I32, if name == "notify_one" { 1 } else { i32::MAX as u128 });
                let null_p = self.b.iconst(Type::Ptr, 0);
                self.emit_futex_syscall(futex_ptr, 129, cnt, null_p);
                return Ok(Some(V::Zst));
            }

            if values.len() == 2
                && name == "wait"
                && self.world.tys.kind(inner_ty) == K::Adt
                && self.world.path(self.world.tys.a(inner_ty)) == "std::sync::poison::condvar::Condvar"
                && self.world.tys.kind(ret_ty) == K::Adt
                && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
                && self.world.tys.args_of(ret_ty).len() == 2
            {
                let guard_ty = values[1].1;
                if let Some((cv_in_off, cv_in_ty)) = self.field_offset_by_name(inner_ty, "inner")?
                    && let Some((cv_f_off, _)) = self.field_offset_by_name(cv_in_ty, "futex")?
                    && let Some((g_lock_off, g_lock_ref_ty)) = self.field_offset_by_name(guard_ty, "lock")?
                    && self.world.tys.kind(g_lock_ref_ty).is_ref()
                    && let Some(mx) = self.mutex_offsets(self.world.tys.inner(g_lock_ref_ty))?
                {
                    let cv_ptr = self.scalar(values[0].0, recv_ty)?;
                    let cv_futex_ptr = self.ptr_add(cv_ptr, cv_in_off + cv_f_off);
                    let g_place = self.spill(values[1].0, guard_ty)?;
                    let g_addr = self.place_addr(g_place, guard_ty, expr)?;
                    let mx_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), g_addr, g_lock_off as i32);
                    let mx_in_ptr = self.ptr_add(mx_ptr, mx.inner_off);
                    let mx_futex_ptr = self.ptr_add(mx_in_ptr, mx.futex_field_off);

                    let fv = self.b.atomic_load(Type::I32, AtomicOrdering::Relaxed, cv_futex_ptr);
                    let zero32 = self.b.iconst(Type::I32, 0);
                    let one32 = self.b.iconst(Type::I32, 1);
                    let two32 = self.b.iconst(Type::I32, 2);
                    let null_p = self.b.iconst(Type::Ptr, 0);
                    let old_mx = self.b.atomic_rmw(RmwOp::Xchg, AtomicOrdering::Release, mx_futex_ptr, zero32);
                    let need_wake = self.b.icmp(IntCC::Eq, old_mx, two32);
                    let wake_mx_bb = self.b.create_block();
                    let sleep_bb = self.b.create_block();
                    let relock_slow_bb = self.b.create_block();
                    let relock_done_bb = self.b.create_block();
                    self.b.brif(need_wake, wake_mx_bb, &[], sleep_bb, &[]);

                    self.b.switch_to_block(wake_mx_bb);
                    self.emit_futex_syscall(mx_futex_ptr, 129, one32, null_p);
                    self.b.jump(sleep_bb, &[]);

                    self.b.switch_to_block(sleep_bb);
                    self.emit_futex_syscall(cv_futex_ptr, 128, fv, null_p);
                    let (_, ok_re) = self
                        .b
                        .atomic_cas(AtomicOrdering::Acquire, AtomicOrdering::Relaxed, mx_futex_ptr, zero32, one32);
                    self.b.brif(ok_re, relock_done_bb, &[], relock_slow_bb, &[]);

                    self.b.switch_to_block(relock_slow_bb);
                    self.b.set_cold(relock_slow_bb);
                    let mx_in_ref = self.world.tys.reference(mx.futex_ty, false);
                    let _ = self.call_ext_method(mx.futex_ty, "lock_contended", &[(V::Scalar(mx_in_ptr), mx_in_ref)], Tys::UNIT, expr)?;
                    if !self.dead() {
                        self.b.jump(relock_done_bb, &[]);
                    }

                    self.b.switch_to_block(relock_done_bb);
                    let p_ptr = self.ptr_add(mx_ptr, mx.poison_off);
                    let poisoned = self.b.atomic_load(Type::I8, AtomicOrdering::Relaxed, p_ptr);
                    let g_out = self.read(Place::Mem(g_addr, None), guard_ty)?;
                    return self.wrap_lock_result(g_out, guard_ty, poisoned, ret_ty, expr);
                }
            }

            if values.len() == 1
                && name == "get"
                && self.world.tys.kind(inner_ty) == K::Adt
                && self.world.path(self.world.tys.a(inner_ty)) == "std::sync::once_lock::OnceLock"
                && self.world.tys.kind(ret_ty) == K::Adt
                && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
                && self.world.tys.args_of(ret_ty).len() == 1
                && self.world.tys.kind(self.world.tys.arg(ret_ty, 0)).is_ref()
            {
                let opt_def = self.world.tys.a(ret_ty);
                if let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
                    && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
                    && let Some((once_off, once_ty)) = self.field_offset_by_name(inner_ty, "once")?
                    && let Some((val_off, _)) = self.field_offset_by_name(inner_ty, "value")?
                    && let Some((once_in_rel, once_in_ty)) = self.field_offset_by_name(once_ty, "inner")?
                    && let Some((sq_rel, _)) = self.field_offset_by_name(once_in_ty, "state_and_queued")?
                {
                    let self_ptr = self.scalar(values[0].0, recv_ty)?;
                    let state_ptr = self.ptr_add(self_ptr, once_off + once_in_rel + sq_rel);
                    let val_ptr = self.ptr_add(self_ptr, val_off);
                    let st = self.b.atomic_load(Type::I32, AtomicOrdering::Acquire, state_ptr);
                    let zero32 = self.b.iconst(Type::I32, 0);
                    let is_done = self.b.icmp(IntCC::Eq, st, zero32);
                    let dest = self.dest(ret_ty)?;
                    let some_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join = self.b.create_block();
                    self.b.brif(is_done, some_bb, &[], none_bb, &[]);
                    self.b.switch_to_block(some_bb);
                    let sv = self.construct(ret_ty, some_v, &[V::Scalar(val_ptr)])?;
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

            if values.len() == 2
                && name == "get_or_init"
                && self.world.tys.kind(inner_ty) == K::Adt
                && self.world.path(self.world.tys.a(inner_ty)) == "std::sync::once_lock::OnceLock"
                && self.world.tys.kind(ret_ty).is_ref()
            {
                if let Some(v) = self.try_lower_once_lock_get_or_init(values[0], values[1], inner_ty, ret_ty, expr)? {
                    return Ok(Some(v));
                }
            }

            if values.len() == 2
                && name == "set"
                && self.world.tys.kind(inner_ty) == K::Adt
                && self.world.path(self.world.tys.a(inner_ty)) == "std::sync::once_lock::OnceLock"
                && self.world.tys.kind(ret_ty) == K::Adt
                && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
                && self.world.tys.args_of(ret_ty).len() == 2
                && self.world.tys.arg(ret_ty, 0) == Tys::UNIT
                && self.world.tys.arg(ret_ty, 1) == values[1].1
            {
                let res_def = self.world.tys.a(ret_ty);
                let val_elem_ty = values[1].1;
                if self.world.tys.args_of(inner_ty) == [val_elem_ty]
                    && let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok")
                    && let Some(err_v) = self.adt_variant_by_name(res_def, "Err")
                    && let Some((once_off, once_ty)) = self.field_offset_by_name(inner_ty, "once")?
                    && let Some((val_off, _)) = self.field_offset_by_name(inner_ty, "value")?
                    && let Some((once_in_rel, once_in_ty)) = self.field_offset_by_name(once_ty, "inner")?
                    && let Some((sq_rel, _)) = self.field_offset_by_name(once_in_ty, "state_and_queued")?
                {
                    let self_ptr = self.scalar(values[0].0, recv_ty)?;
                    let state_ptr = self.ptr_add(self_ptr, once_off + once_in_rel + sq_rel);
                    let val_ptr = self.ptr_add(self_ptr, val_off);
                    let val_place = self.spill(values[1].0, val_elem_ty)?;
                    let dest = self.dest(ret_ty)?;

                    let complete32 = self.b.iconst(Type::I32, 0);
                    let running32 = self.b.iconst(Type::I32, 1);
                    let queued32 = self.b.iconst(Type::I32, 4);
                    let state_mask32 = self.b.iconst(Type::I32, 3);
                    let zero32 = self.b.iconst(Type::I32, 0);

                    let fast_st = self.b.atomic_load(Type::I32, AtomicOrdering::Acquire, state_ptr);
                    let is_done = self.b.icmp(IntCC::Eq, fast_st, complete32);
                    let err_bb = self.b.create_block();
                    let slow_loop = self.b.create_block();
                    let check_run = self.b.create_block();
                    let wait_bb = self.b.create_block();
                    let try_cas_bb = self.b.create_block();
                    let init_bb = self.b.create_block();
                    let wake_bb = self.b.create_block();
                    let ok_bb = self.b.create_block();
                    let join = self.b.create_block();
                    self.b.brif(is_done, err_bb, &[], slow_loop, &[]);

                    self.b.switch_to_block(slow_loop);
                    let cur = self.b.atomic_load(Type::I32, AtomicOrdering::Acquire, state_ptr);
                    let cur_state = self.b.binary(BinaryOp::Band, cur, state_mask32);
                    let now_complete = self.b.icmp(IntCC::Eq, cur_state, complete32);
                    self.b.brif(now_complete, err_bb, &[], check_run, &[]);

                    self.b.switch_to_block(check_run);
                    let is_running = self.b.icmp(IntCC::Eq, cur_state, running32);
                    self.b.brif(is_running, wait_bb, &[], try_cas_bb, &[]);

                    self.b.switch_to_block(wait_bb);
                    let yield_sig = Signature {
                        params: vec![],
                        returns: vec![AbiParam::new(Type::I32)],
                        call_conv: CallConv::C,
                        variadic: None,
                    };
                    let sched_yield =
                        self.ctx
                            .get_or_declare_func(self.module, "sched_yield", yield_sig, Linkage::Import, Visibility::Default);
                    let _ = self.b.call(sched_yield, &[], &[Type::I32]);
                    self.b.jump(slow_loop, &[]);

                    self.b.switch_to_block(try_cas_bb);
                    let q_bit = self.b.binary(BinaryOp::Band, cur, queued32);
                    let next_st = self.b.binary(BinaryOp::Bor, running32, q_bit);
                    let (_, won) = self
                        .b
                        .atomic_cas(AtomicOrdering::Acquire, AtomicOrdering::Relaxed, state_ptr, cur, next_st);
                    self.b.brif(won, init_bb, &[], slow_loop, &[]);

                    self.b.switch_to_block(init_bb);
                    let init_v = self.read(val_place, val_elem_ty)?;
                    self.store(Place::Mem(val_ptr, None), init_v, val_elem_ty)?;
                    let old = self.b.atomic_rmw(RmwOp::Xchg, AtomicOrdering::Release, state_ptr, complete32);
                    let had_q = self.b.binary(BinaryOp::Band, old, queued32);
                    let need_wake = self.b.icmp(IntCC::Ne, had_q, zero32);
                    self.b.brif(need_wake, wake_bb, &[], ok_bb, &[]);

                    self.b.switch_to_block(wake_bb);
                    self.b.set_cold(wake_bb);
                    let cnt = self.b.iconst(Type::I32, i32::MAX as u128);
                    let null_p = self.b.iconst(Type::Ptr, 0);
                    self.emit_futex_syscall(state_ptr, 129, cnt, null_p);
                    self.b.jump(ok_bb, &[]);

                    self.b.switch_to_block(ok_bb);
                    let ov = self.construct(ret_ty, ok_v, &[V::Zst])?;
                    if let Some(d) = dest {
                        self.store(d, ov, ret_ty)?;
                    }
                    self.b.jump(join, &[]);

                    self.b.switch_to_block(err_bb);
                    let ev_in = self.read(val_place, val_elem_ty)?;
                    let ev = self.construct(ret_ty, err_v, &[ev_in])?;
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

            if let Some(hs) = self.hash_set_layout(inner_ty)? {
                let map_ptr = self.scalar(values[0].0, recv_ty)?;
                match name.as_str() {
                    "len" if values.len() == 1 && ret_ty == Tys::USIZE => {
                        let items = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hs.items_off as i32);
                        return Ok(Some(V::Scalar(items)));
                    }
                    "is_empty" if values.len() == 1 && ret_ty == Tys::BOOL => {
                        let items = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hs.items_off as i32);
                        let zero = self.b.iconst(Type::I64, 0);
                        return Ok(Some(V::Scalar(self.b.icmp(IntCC::Eq, items, zero))));
                    }
                    "contains" if values.len() == 2 && ret_ty == Tys::BOOL => {
                        let hb_addr = self.ptr_add(map_ptr, hs.hb_off);
                        let Some(hash) = self.emit_compute_hash(hb_addr, hs.s_ty, values[1].0, values[1].1, expr)? else {
                            return Ok(None);
                        };
                        let ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, hs.ctrl_off as i32);
                        let mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hs.mask_off as i32);
                        let Some((found, _, _)) = self.emit_probe_find(ctrl, mask, hash, &hs, values[1].0, values[1].1, expr)? else {
                            return Ok(None);
                        };
                        return Ok(Some(V::Scalar(found)));
                    }
                    "insert" if values.len() == 2 && values[1].1 == hs.k_ty && ret_ty == Tys::BOOL => {
                        let Some(alloc_fn) = self.alloc_import("__rust_alloc") else {
                            return Ok(None);
                        };
                        let Some(dealloc_fn) = self.alloc_import("__rust_dealloc") else {
                            return Ok(None);
                        };
                        let k_lay = self.lay(hs.k_ty)?;
                        let k_slot = self.slot(k_lay.size.max(1), k_lay.align)?;
                        self.store(Place::Mem(k_slot, None), values[1].0, hs.k_ty)?;
                        let k_ref_ty = self.world.tys.reference(hs.k_ty, false);
                        let hb_addr = self.ptr_add(map_ptr, hs.hb_off);
                        let Some(hash) = self.emit_compute_hash(hb_addr, hs.s_ty, V::Scalar(k_slot), k_ref_ty, expr)? else {
                            return Ok(None);
                        };
                        let ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, hs.ctrl_off as i32);
                        let mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hs.mask_off as i32);
                        let Some((found, _, _)) = self.emit_probe_find(ctrl, mask, hash, &hs, V::Scalar(k_slot), k_ref_ty, expr)? else {
                            return Ok(None);
                        };
                        let res_var = self.b.declare_var(Type::I8);
                        let exists_bb = self.b.create_block();
                        let insert_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        self.b.brif(found, exists_bb, &[], insert_bb, &[]);

                        self.b.switch_to_block(exists_bb);
                        if self.needs_drop(hs.k_ty)? {
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(k_slot, hs.k_ty, pad)?;
                        }
                        if !self.dead() {
                            let f8 = self.b.iconst(Type::I8, 0);
                            self.b.def_var(res_var, f8);
                            self.b.jump(done_bb, &[]);
                        }

                        self.b.switch_to_block(insert_bb);
                        let growth = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hs.growth_off as i32);
                        let zero64 = self.b.iconst(Type::I64, 0);
                        let one64 = self.b.iconst(Type::I64, 1);
                        let need_grow = self.b.icmp(IntCC::Eq, growth, zero64);
                        let grow_bb = self.b.create_block();
                        let place_bb = self.b.create_block();
                        self.b.brif(need_grow, grow_bb, &[], place_bb, &[]);

                        self.b.switch_to_block(grow_bb);
                        self.b.set_cold(grow_bb);
                        let old_ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, hs.ctrl_off as i32);
                        let old_mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hs.mask_off as i32);
                        let old_is_empty = self.b.icmp(IntCC::Eq, old_mask, zero64);
                        let four64 = self.b.iconst(Type::I64, 4);
                        let old_n = self.b.binary(BinaryOp::Iadd, old_mask, one64);
                        let doubled_n = self.b.binary(BinaryOp::Ishl, old_n, one64);
                        let new_n = self.b.select(old_is_empty, four64, doubled_n);
                        let (new_ctrl, new_mask, init_growth) = self.emit_alloc_raw_table(alloc_fn, new_n, hs.kv_size, hs.kv_align);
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
                        let old_bptr = self.emit_bucket_ptr(old_ctrl, oi, hs.kv_size);
                        let old_kptr = self.ptr_add(old_bptr, hs.k_off);
                        let Some(eh) = self.emit_compute_hash(hb_addr, hs.s_ty, V::Scalar(old_kptr), k_ref_ty, expr)? else {
                            return Ok(None);
                        };
                        let shift57 = self.b.iconst(Type::I64, 57);
                        let eh2_64 = self.b.binary(BinaryOp::Ushr, eh, shift57);
                        let eh2 = self.b.cast(CastOp::Trunc, Type::I8, eh2_64);
                        let (new_idx, _) = self.emit_probe_empty_or_deleted(new_ctrl, new_mask, eh);
                        self.emit_set_ctrl(new_ctrl, new_mask, new_idx, eh2);
                        if hs.kv_size > 0 {
                            let new_bptr = self.emit_bucket_ptr(new_ctrl, new_idx, hs.kv_size);
                            let sz_v = self.b.iconst(Type::I64, hs.kv_size as u128);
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
                        let table_align = hs.kv_align.max(16);
                        let (old_ctrl_off, old_alloc_size) = self.emit_raw_table_sizes(old_n, hs.kv_size, table_align);
                        let old_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, old_ctrl_off);
                        let old_base = self.b.binary(BinaryOp::Isub, old_ctrl, old_off_p);
                        let align_v = self.b.iconst(Type::I64, table_align as u128);
                        self.b.call(dealloc_fn, &[old_base, old_alloc_size, align_v], &[]);
                        self.b.jump(commit_grow_bb, &[]);

                        self.b.switch_to_block(commit_grow_bb);
                        let final_ng = self.b.use_var(new_growth_var);
                        self.b.store(MemFlags::aligned(8), new_ctrl, map_ptr, hs.ctrl_off as i32);
                        self.b.store(MemFlags::aligned(8), new_mask, map_ptr, hs.mask_off as i32);
                        self.b.store(MemFlags::aligned(8), final_ng, map_ptr, hs.growth_off as i32);
                        self.b.jump(place_bb, &[]);

                        self.b.switch_to_block(place_bb);
                        let cur_ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, hs.ctrl_off as i32);
                        let cur_mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hs.mask_off as i32);
                        let (ins_idx, old_slot_tag) = self.emit_probe_empty_or_deleted(cur_ctrl, cur_mask, hash);
                        let shift57 = self.b.iconst(Type::I64, 57);
                        let h2_64 = self.b.binary(BinaryOp::Ushr, hash, shift57);
                        let h2 = self.b.cast(CastOp::Trunc, Type::I8, h2_64);
                        self.emit_set_ctrl(cur_ctrl, cur_mask, ins_idx, h2);
                        let empty_tag = self.b.iconst(Type::I8, 0xff);
                        let was_empty = self.b.icmp(IntCC::Eq, old_slot_tag, empty_tag);
                        let cur_g = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hs.growth_off as i32);
                        let dec_g = self.b.binary(BinaryOp::Isub, cur_g, one64);
                        let next_g = self.b.select(was_empty, dec_g, cur_g);
                        self.b.store(MemFlags::aligned(8), next_g, map_ptr, hs.growth_off as i32);
                        let ins_bptr = self.emit_bucket_ptr(cur_ctrl, ins_idx, hs.kv_size);
                        if k_lay.size > 0 {
                            let dst_k = self.ptr_add(ins_bptr, hs.k_off);
                            let ksz = self.b.iconst(Type::I64, k_lay.size as u128);
                            self.b.memcpy(dst_k, k_slot, ksz);
                        }
                        let items = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hs.items_off as i32);
                        let next_items = self.b.binary(BinaryOp::Iadd, items, one64);
                        self.b.store(MemFlags::aligned(8), next_items, map_ptr, hs.items_off as i32);
                        let t8 = self.b.iconst(Type::I8, 1);
                        self.b.def_var(res_var, t8);
                        self.b.jump(done_bb, &[]);

                        self.b.switch_to_block(done_bb);
                        return Ok(Some(V::Scalar(self.b.use_var(res_var))));
                    }
                    "remove" if values.len() == 2 && ret_ty == Tys::BOOL => {
                        let hb_addr = self.ptr_add(map_ptr, hs.hb_off);
                        let Some(hash) = self.emit_compute_hash(hb_addr, hs.s_ty, values[1].0, values[1].1, expr)? else {
                            return Ok(None);
                        };
                        let ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, hs.ctrl_off as i32);
                        let mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hs.mask_off as i32);
                        let Some((found, idx, bptr)) = self.emit_probe_find(ctrl, mask, hash, &hs, values[1].0, values[1].1, expr)? else {
                            return Ok(None);
                        };
                        let rm_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        self.b.brif(found, rm_bb, &[], done_bb, &[]);
                        self.b.switch_to_block(rm_bb);
                        let del_tag = self.b.iconst(Type::I8, 0x80);
                        self.emit_set_ctrl(ctrl, mask, idx, del_tag);
                        let items = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hs.items_off as i32);
                        let one64 = self.b.iconst(Type::I64, 1);
                        let next_items = self.b.binary(BinaryOp::Isub, items, one64);
                        self.b.store(MemFlags::aligned(8), next_items, map_ptr, hs.items_off as i32);
                        if self.needs_drop(hs.k_ty)? {
                            let k_ptr = self.ptr_add(bptr, hs.k_off);
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(k_ptr, hs.k_ty, pad)?;
                        }
                        if !self.dead() {
                            self.b.jump(done_bb, &[]);
                        }
                        self.b.switch_to_block(done_bb);
                        return Ok(Some(V::Scalar(found)));
                    }
                    _ => {}
                }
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

    #[inline(never)]
    fn try_lower_once_lock_get_or_init(
        &mut self,
        (self_val, self_ty): (V, Ty),
        (f_val, f_ty): (V, Ty),
        inner_ty: Ty,
        ret_ty: Ty,
        expr: u32,
    ) -> R<Option<V>> {
        let val_elem_ty = self.world.tys.inner(ret_ty);
        if self.world.tys.args_of(inner_ty) != [val_elem_ty] {
            return Ok(None);
        }
        let Some((once_off, once_ty)) = self.field_offset_by_name(inner_ty, "once")? else {
            return Ok(None);
        };
        let Some((val_off, _)) = self.field_offset_by_name(inner_ty, "value")? else {
            return Ok(None);
        };
        let Some((once_in_rel, once_in_ty)) = self.field_offset_by_name(once_ty, "inner")? else {
            return Ok(None);
        };
        let Some((sq_rel, _)) = self.field_offset_by_name(once_in_ty, "state_and_queued")? else {
            return Ok(None);
        };
        let self_ptr = self.scalar(self_val, self_ty)?;
        let once_in_ptr = self.ptr_add(self_ptr, once_off + once_in_rel);
        let state_ptr = self.ptr_add(once_in_ptr, sq_rel);
        let val_ptr = self.ptr_add(self_ptr, val_off);

        let complete32 = self.b.iconst(Type::I32, 0);
        let running32 = self.b.iconst(Type::I32, 1);
        let queued32 = self.b.iconst(Type::I32, 4);
        let state_mask32 = self.b.iconst(Type::I32, 3);
        let zero32 = self.b.iconst(Type::I32, 0);

        let fast_st = self.b.atomic_load(Type::I32, AtomicOrdering::Acquire, state_ptr);
        let is_done = self.b.icmp(IntCC::Eq, fast_st, complete32);
        let done_drop_f = self.b.create_block();
        let slow_loop = self.b.create_block();
        let check_run = self.b.create_block();
        let wait_bb = self.b.create_block();
        let try_cas_bb = self.b.create_block();
        let init_bb = self.b.create_block();
        let ret_bb = self.b.create_block();
        self.b.brif(is_done, done_drop_f, &[], slow_loop, &[]);

        self.b.switch_to_block(done_drop_f);
        if self.needs_drop(f_ty)? {
            let fp = self.spill(f_val, f_ty)?;
            let fa = self.place_addr(fp, f_ty, expr)?;
            let pad = self.cleanup_pad()?;
            self.drop_glue(fa, f_ty, pad)?;
        }
        if !self.dead() {
            self.b.jump(ret_bb, &[]);
        }

        self.b.switch_to_block(slow_loop);
        let cur = self.b.atomic_load(Type::I32, AtomicOrdering::Acquire, state_ptr);
        let cur_state = self.b.binary(BinaryOp::Band, cur, state_mask32);
        let now_complete = self.b.icmp(IntCC::Eq, cur_state, complete32);
        self.b.brif(now_complete, done_drop_f, &[], check_run, &[]);

        self.b.switch_to_block(check_run);
        let is_running = self.b.icmp(IntCC::Eq, cur_state, running32);
        self.b.brif(is_running, wait_bb, &[], try_cas_bb, &[]);

        self.b.switch_to_block(wait_bb);
        let yield_sig = Signature {
            params: vec![],
            returns: vec![AbiParam::new(Type::I32)],
            call_conv: CallConv::C,
            variadic: None,
        };
        let sched_yield = self
            .ctx
            .get_or_declare_func(self.module, "sched_yield", yield_sig, Linkage::Import, Visibility::Default);
        let _ = self.b.call(sched_yield, &[], &[Type::I32]);
        self.b.jump(slow_loop, &[]);

        self.b.switch_to_block(try_cas_bb);
        let q_bit = self.b.binary(BinaryOp::Band, cur, queued32);
        let next_st = self.b.binary(BinaryOp::Bor, running32, q_bit);
        let (_, won) = self
            .b
            .atomic_cas(AtomicOrdering::Acquire, AtomicOrdering::Relaxed, state_ptr, cur, next_st);
        self.b.brif(won, init_bb, &[], slow_loop, &[]);

        let ol_catch = self.b.create_block();
        let ol_exc = self.b.append_block_param(ol_catch, Type::Ptr);
        self.b.set_cold(ol_catch);
        self.b.set_catch(ol_catch);

        self.b.switch_to_block(init_bb);
        let init_val = self.call_callable_val_with_pad(f_val, f_ty, &[], val_elem_ty, Some(ol_catch), expr)?;
        if !self.dead() {
            self.store(Place::Mem(val_ptr, None), init_val, val_elem_ty)?;
            let old = self.b.atomic_rmw(RmwOp::Xchg, AtomicOrdering::Release, state_ptr, complete32);
            let had_q = self.b.binary(BinaryOp::Band, old, queued32);
            let need_wake = self.b.icmp(IntCC::Ne, had_q, zero32);
            let wake_bb = self.b.create_block();
            self.b.brif(need_wake, wake_bb, &[], ret_bb, &[]);

            self.b.switch_to_block(wake_bb);
            self.b.set_cold(wake_bb);
            let cnt = self.b.iconst(Type::I32, i32::MAX as u128);
            let null_p = self.b.iconst(Type::Ptr, 0);
            self.emit_futex_syscall(state_ptr, 129, cnt, null_p);
            self.b.jump(ret_bb, &[]);
        }

        self.b.switch_to_block(ol_catch);
        let poisoned32 = self.b.iconst(Type::I32, 2);
        let old_p = self.b.atomic_rmw(RmwOp::Xchg, AtomicOrdering::Release, state_ptr, poisoned32);
        let had_qp = self.b.binary(BinaryOp::Band, old_p, queued32);
        let need_wp = self.b.icmp(IntCC::Ne, had_qp, zero32);
        let wake_p_bb = self.b.create_block();
        let res_p_bb = self.b.create_block();
        self.b.brif(need_wp, wake_p_bb, &[], res_p_bb, &[]);
        self.b.switch_to_block(wake_p_bb);
        let cnt_p = self.b.iconst(Type::I32, i32::MAX as u128);
        let null_p = self.b.iconst(Type::Ptr, 0);
        self.emit_futex_syscall(state_ptr, 129, cnt_p, null_p);
        self.b.jump(res_p_bb, &[]);
        self.b.switch_to_block(res_p_bb);
        let rsig_p = Signature {
            params: vec![AbiParam::new(Type::Ptr)],
            returns: vec![],
            call_conv: CallConv::C,
            variadic: None,
        };
        let ur_p = self
            .ctx
            .get_or_declare_func(self.module, "_Unwind_Resume", rsig_p, Linkage::Import, Visibility::Default);
        self.b.call(ur_p, &[ol_exc], &[]);
        self.b.trap();

        self.b.switch_to_block(ret_bb);
        Ok(Some(V::Scalar(val_ptr)))
    }

    #[inline(never)]
    fn try_lower_env_var_os(&mut self, (key_val, key_ty): (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let opt_def = self.world.tys.a(ret_ty);
        let os_ty = self.world.tys.arg(ret_ty, 0);
        if self.world.tys.kind(os_ty) != K::Adt || self.world.path(self.world.tys.a(os_ty)) != "std::ffi::os_str::OsString" {
            return Ok(None);
        }
        let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
            return Ok(None);
        };
        let Some(none_v) = self.adt_variant_by_name(opt_def, "None") else {
            return Ok(None);
        };
        let (kptr, klen) = if self.world.tys.kind(key_ty).is_ref() {
            let kinner = self.world.tys.inner(key_ty);
            let Some((p, l, elem)) = self.extract_slice_pair(key_val, key_ty, kinner)? else {
                return Ok(None);
            };
            if elem != Tys::U8 {
                return Ok(None);
            }
            (p, l)
        } else {
            let kp = self.spill(key_val, key_ty)?;
            let ka = self.place_addr(kp, key_ty, expr)?;
            let kref = self.world.tys.reference(key_ty, false);
            let Some((p, l, elem)) = self.extract_slice_pair(V::Scalar(ka), kref, key_ty)? else {
                return Ok(None);
            };
            if elem != Tys::U8 {
                return Ok(None);
            }
            (p, l)
        };
        let Some((in1_off, buf_ty)) = self.field_offset_by_name(os_ty, "inner")? else {
            return Ok(None);
        };
        let Some((in2_off, vec_ty)) = self.field_offset_by_name(buf_ty, "inner")? else {
            return Ok(None);
        };
        if self.vec_field_offsets(vec_ty)?.is_none() {
            return Ok(None);
        }
        let Some(alloc_fn) = self.alloc_import("__rust_alloc") else {
            return Ok(None);
        };
        let Some(dealloc_fn) = self.alloc_import("__rust_dealloc") else {
            return Ok(None);
        };
        let getenv_sig = Signature {
            params: vec![AbiParam::new(Type::Ptr)],
            returns: vec![AbiParam::new(Type::Ptr)],
            call_conv: CallConv::C,
            variadic: None,
        };
        let getenv_fn = self
            .ctx
            .get_or_declare_func(self.module, "getenv", getenv_sig, Linkage::Import, Visibility::Default);
        let strlen_sig = Signature {
            params: vec![AbiParam::new(Type::Ptr)],
            returns: vec![AbiParam::new(Type::I64)],
            call_conv: CallConv::C,
            variadic: None,
        };
        let strlen_fn = self
            .ctx
            .get_or_declare_func(self.module, "strlen", strlen_sig, Linkage::Import, Visibility::Default);
        let memchr_sig = Signature {
            params: vec![AbiParam::new(Type::Ptr), AbiParam::new(Type::I32), AbiParam::new(Type::I64)],
            returns: vec![AbiParam::new(Type::Ptr)],
            call_conv: CallConv::C,
            variadic: None,
        };
        let memchr_fn = self
            .ctx
            .get_or_declare_func(self.module, "memchr", memchr_sig, Linkage::Import, Visibility::Default);

        let dest = self.dest(ret_ty)?;
        let zero32 = self.b.iconst(Type::I32, 0);
        let zero8 = self.b.iconst(Type::I8, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let null_p = self.b.iconst(Type::Ptr, 0);

        let nul_hit = self.b.call(memchr_fn, &[kptr, zero32, klen], &[Type::Ptr])[0];
        let has_nul = self.b.icmp(IntCC::Ne, nul_hit, null_p);
        let none_bb = self.b.create_block();
        let lookup_bb = self.b.create_block();
        let found_bb = self.b.create_block();
        let join = self.b.create_block();
        self.b.brif(has_nul, none_bb, &[], lookup_bb, &[]);

        self.b.switch_to_block(lookup_bb);
        let buf_sz = self.b.binary(BinaryOp::Iadd, klen, one64);
        let kbuf = self.b.call(alloc_fn, &[buf_sz, one64], &[Type::Ptr])[0];
        self.b.memcpy(kbuf, kptr, klen);
        let klen_p = self.b.cast(CastOp::Bitcast, Type::Ptr, klen);
        let nul_dst = self.b.binary(BinaryOp::Iadd, kbuf, klen_p);
        self.b.store(MemFlags::aligned(1), zero8, nul_dst, 0);
        let val_c = self.b.call(getenv_fn, &[kbuf], &[Type::Ptr])[0];
        self.b.call(dealloc_fn, &[kbuf, buf_sz, one64], &[]);
        let is_null = self.b.icmp(IntCC::Eq, val_c, null_p);
        self.b.brif(is_null, none_bb, &[], found_bb, &[]);

        self.b.switch_to_block(found_bb);
        let vlen = self.b.call(strlen_fn, &[val_c], &[Type::I64])[0];
        let Some(vec_val) = self.alloc_vec_from_slice(val_c, vlen, vec_ty, expr)? else {
            return Ok(None);
        };
        let os_lay = self.lay(os_ty)?;
        let os_slot = self.slot(os_lay.size.max(1), os_lay.align)?;
        let v_dst = self.ptr_add(os_slot, in1_off + in2_off);
        self.store(Place::Mem(v_dst, None), vec_val, vec_ty)?;
        let os_val = self.canonical_owned(os_slot, os_ty)?;
        let sv = self.construct(ret_ty, some_v, &[os_val])?;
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
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    fn arc_layout(&mut self, ty: Ty) -> R<Option<(Ty, Ty, u64, u64, u64, u64, u32, bool)>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let def = self.world.tys.a(ty);
        let p = self.world.path(def);
        if !matches!(p.as_str(), "alloc::rcs::arc::Arc" | "alloc::sync::Arc") {
            return Ok(None);
        }
        let args = self.world.tys.args_of(ty).to_vec();
        if args.is_empty() {
            return Ok(None);
        }
        let elem_ty = args[0];
        if self.lay(elem_ty)?.repr == crate::world::Repr::Unsized {
            return Ok(None);
        }
        let is_system = if args.len() >= 2 && self.world.tys.kind(args[1]) == K::Adt {
            let ap = self.world.path(self.world.tys.a(args[1]));
            if ap == "std::alloc::System" {
                true
            } else if ap == "alloc::alloc::Global" {
                false
            } else {
                return Ok(None);
            }
        } else {
            false
        };
        let Some((ptr_off, ptr_ty)) = self.field_offset_by_name(ty, "ptr")? else {
            return Ok(None);
        };
        if ptr_off != 0 || self.world.tys.kind(ptr_ty) != K::Adt || self.world.tys.args_of(ptr_ty).is_empty() {
            return Ok(None);
        }
        let inner_ty = self.world.tys.arg(ptr_ty, 0);
        let Some((strong_off, _)) = self.field_offset_by_name(inner_ty, "strong")? else {
            return Ok(None);
        };
        let Some((weak_off, _)) = self.field_offset_by_name(inner_ty, "weak")? else {
            return Ok(None);
        };
        let Some((data_off, _)) = self.field_offset_by_name(inner_ty, "data")? else {
            return Ok(None);
        };
        let inner_lay = self.lay(inner_ty)?;
        Ok(Some((
            elem_ty,
            inner_ty,
            strong_off,
            weak_off,
            data_off,
            inner_lay.size,
            inner_lay.align,
            is_system,
        )))
    }

    #[inline(never)]
    fn try_drop_arc(&mut self, addr: Value, ty: Ty, state: &mut DropState) -> R<bool> {
        let Some((elem_ty, _, strong_off, weak_off, data_off, inner_size, inner_align, is_system)) = self.arc_layout(ty)? else {
            return Ok(false);
        };
        let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
        let strong_ptr = self.ptr_add(inner_ptr, strong_off);
        let one64 = self.b.iconst(Type::I64, 1);
        let old_strong = self.b.atomic_rmw(RmwOp::Sub, AtomicOrdering::AcqRel, strong_ptr, one64);
        let is_last_strong = self.b.icmp(IntCC::Eq, old_strong, one64);
        let drop_data_bb = self.b.create_block();
        let dec_weak_bb = self.b.create_block();
        let free_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(is_last_strong, drop_data_bb, &[], done_bb, &[]);

        self.b.switch_to_block(drop_data_bb);
        if self.needs_drop(elem_ty)? {
            let data_ptr = self.ptr_add(inner_ptr, data_off);
            state.depth += 1;
            self.drop_glue_depth(data_ptr, elem_ty, state)?;
            state.depth -= 1;
        }
        if !self.dead() {
            self.b.jump(dec_weak_bb, &[]);
        }

        self.b.switch_to_block(dec_weak_bb);
        let weak_ptr = self.ptr_add(inner_ptr, weak_off);
        let old_weak = self.b.atomic_rmw(RmwOp::Sub, AtomicOrdering::AcqRel, weak_ptr, one64);
        let is_last_weak = self.b.icmp(IntCC::Eq, old_weak, one64);
        self.b.brif(is_last_weak, free_bb, &[], done_bb, &[]);

        self.b.switch_to_block(free_bb);
        if inner_size > 0 {
            if is_system {
                let free_sig = Signature {
                    params: vec![AbiParam::new(Type::Ptr)],
                    returns: vec![],
                    call_conv: CallConv::C,
                    variadic: None,
                };
                let free_fn = self
                    .ctx
                    .get_or_declare_func(self.module, "free", free_sig, Linkage::Import, Visibility::Default);
                self.b.call(free_fn, &[inner_ptr], &[]);
            } else if let Some(dealloc_fn) = self.alloc_import("__rust_dealloc") {
                let sz = self.b.iconst(Type::I64, inner_size as u128);
                let al = self.b.iconst(Type::I64, inner_align as u128);
                self.b.call(dealloc_fn, &[inner_ptr, sz, al], &[]);
            }
        }
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        Ok(true)
    }

    #[inline(never)]
    fn try_drop_thread_packet(&mut self, addr: Value, ty: Ty, state: &mut DropState) -> R<bool> {
        let Some((scope_off, scope_opt_ty)) = self.field_offset_by_name(ty, "scope")? else {
            return Ok(false);
        };
        let Some((res_off, res_cell_ty)) = self.field_offset_by_name(ty, "result")? else {
            return Ok(false);
        };
        let Some((res_val_rel, res_opt_ty)) = self.field_offset_by_name(res_cell_ty, "value")? else {
            return Ok(false);
        };
        let res_opt_addr = self.ptr_add(addr, res_off + res_val_rel);
        let res_opt_place = Place::Mem(res_opt_addr, None);
        let panic_var = self.b.declare_var(Type::I8);
        let zero8 = self.b.iconst(Type::I8, 0);
        let one8 = self.b.iconst(Type::I8, 1);
        self.b.def_var(panic_var, zero8);

        if self.world.tys.kind(res_opt_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(res_opt_ty))
            && let Some(some_v) = self.adt_variant_by_name(self.world.tys.a(res_opt_ty), "Some")
        {
            let inner_res_ty = self.world.tys.arg(res_opt_ty, 0);
            if self.world.tys.kind(inner_res_ty) == K::Adt
                && self.world.prelude_def("Result", true) == Some(self.world.tys.a(inner_res_ty))
                && let Some(err_v) = self.adt_variant_by_name(self.world.tys.a(inner_res_ty), "Err")
                && let Some(is_some) = self.variant_test(res_opt_place, res_opt_ty, some_v)?
            {
                let chk_err_bb = self.b.create_block();
                let after_chk_bb = self.b.create_block();
                self.b.brif(is_some, chk_err_bb, &[], after_chk_bb, &[]);
                self.b.switch_to_block(chk_err_bb);
                let inner_p = self.project_field_any(res_opt_place, res_opt_ty, some_v, 0, 0)?;
                if let Some(is_err) = self.variant_test(inner_p, inner_res_ty, err_v)? {
                    self.b.def_var(panic_var, is_err);
                }
                self.b.jump(after_chk_bb, &[]);
                self.b.switch_to_block(after_chk_bb);
            }
        }

        if self.needs_drop(res_opt_ty)? {
            state.depth += 1;
            self.drop_glue_depth(res_opt_addr, res_opt_ty, state)?;
            state.depth -= 1;
        }

        if !self.dead()
            && self.world.tys.kind(scope_opt_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(scope_opt_ty))
            && let Some(some_v) = self.adt_variant_by_name(self.world.tys.a(scope_opt_ty), "Some")
        {
            let arc_sd_ty = self.world.tys.arg(scope_opt_ty, 0);
            if let Some((sd_ty, _, _, _, sd_data_off, _, _, _)) = self.arc_layout(arc_sd_ty)?
                && let Some((num_off, _)) = self.field_offset_by_name(sd_ty, "num_running_threads")?
                && let Some((pan_off, _)) = self.field_offset_by_name(sd_ty, "a_thread_panicked")?
                && let Some((mt_off, mt_ty)) = self.field_offset_by_name(sd_ty, "main_thread")?
            {
                let scope_addr = self.ptr_add(addr, scope_off);
                let scope_place = Place::Mem(scope_addr, None);
                if let Some(has_scope) = self.variant_test(scope_place, scope_opt_ty, some_v)? {
                    let dec_bb = self.b.create_block();
                    let set_pan_bb = self.b.create_block();
                    let sub_bb = self.b.create_block();
                    let unpark_bb = self.b.create_block();
                    let drop_arc_bb = self.b.create_block();
                    let done_bb = self.b.create_block();
                    self.b.brif(has_scope, dec_bb, &[], done_bb, &[]);

                    self.b.switch_to_block(dec_bb);
                    let arc_p = self.project_field_any(scope_place, scope_opt_ty, some_v, 0, 0)?;
                    let arc_addr = self.place_addr(arc_p, arc_sd_ty, 0)?;
                    let arc_inner = self.b.load(Type::Ptr, MemFlags::aligned(8), arc_addr, 0);
                    let sd_ptr = self.ptr_add(arc_inner, sd_data_off);
                    let upan = self.b.use_var(panic_var);
                    self.b.brif(upan, set_pan_bb, &[], sub_bb, &[]);

                    self.b.switch_to_block(set_pan_bb);
                    let pan_ptr = self.ptr_add(sd_ptr, pan_off);
                    self.b.atomic_store(AtomicOrdering::Relaxed, one8, pan_ptr);
                    self.b.jump(sub_bb, &[]);

                    self.b.switch_to_block(sub_bb);
                    let num_ptr = self.ptr_add(sd_ptr, num_off);
                    let one64 = self.b.iconst(Type::I64, 1);
                    let old_n = self.b.atomic_rmw(RmwOp::Sub, AtomicOrdering::Release, num_ptr, one64);
                    let wake = self.b.icmp(IntCC::Eq, old_n, one64);
                    self.b.brif(wake, unpark_bb, &[], drop_arc_bb, &[]);

                    self.b.switch_to_block(unpark_bb);
                    let mt_ptr = self.ptr_add(sd_ptr, mt_off);
                    self.emit_thread_unpark(mt_ptr, mt_ty)?;
                    self.b.jump(drop_arc_bb, &[]);

                    self.b.switch_to_block(drop_arc_bb);
                    state.depth += 1;
                    self.drop_glue_depth(arc_addr, arc_sd_ty, state)?;
                    state.depth -= 1;
                    if !self.dead() {
                        self.b.jump(done_bb, &[]);
                    }

                    self.b.switch_to_block(done_bb);
                }
            }
        }
        Ok(true)
    }

    fn emit_arc_alloc_init(&mut self, arc_ty: Ty, data_val: V, init_strong: u128) -> R<Option<Value>> {
        let Some((elem_ty, _, strong_off, weak_off, data_off, inner_size, inner_align, is_system)) = self.arc_layout(arc_ty)? else {
            return Ok(None);
        };
        let ptr = if is_system {
            let calloc_sig = Signature {
                params: vec![AbiParam::new(Type::I64), AbiParam::new(Type::I64)],
                returns: vec![AbiParam::new(Type::Ptr)],
                call_conv: CallConv::C,
                variadic: None,
            };
            let calloc_fn = self
                .ctx
                .get_or_declare_func(self.module, "calloc", calloc_sig, Linkage::Import, Visibility::Default);
            let one64 = self.b.iconst(Type::I64, 1);
            let sz = self.b.iconst(Type::I64, inner_size.max(1) as u128);
            self.b.call(calloc_fn, &[one64, sz], &[Type::Ptr])[0]
        } else {
            let Some(alloc_fn) = self.alloc_import("__rust_alloc") else {
                return Ok(None);
            };
            let sz = self.b.iconst(Type::I64, inner_size.max(1) as u128);
            let al = self.b.iconst(Type::I64, inner_align.max(1) as u128);
            self.b.call(alloc_fn, &[sz, al], &[Type::Ptr])[0]
        };
        let s_val = self.b.iconst(Type::I64, init_strong);
        let w_val = self.b.iconst(Type::I64, 1);
        self.b.store(MemFlags::aligned(8), s_val, ptr, strong_off as i32);
        self.b.store(MemFlags::aligned(8), w_val, ptr, weak_off as i32);
        let data_ptr = self.ptr_add(ptr, data_off);
        self.store(Place::Mem(data_ptr, None), data_val, elem_ty)?;
        Ok(Some(ptr))
    }

    fn emit_fresh_thread_handle(&mut self, thread_ty: Ty) -> R<Option<V>> {
        let Some((pin_off, pin_ty)) = self.field_offset_by_name(thread_ty, "inner")? else {
            return Ok(None);
        };
        let Some((arc_rel, arc_ty)) = self.field_offset_by_name(pin_ty, "pointer")? else {
            return Ok(None);
        };
        let Some((inner_ty, _, strong_off, weak_off, data_off, inner_size, _, true)) = self.arc_layout(arc_ty)? else {
            return Ok(None);
        };
        let calloc_sig = Signature {
            params: vec![AbiParam::new(Type::I64), AbiParam::new(Type::I64)],
            returns: vec![AbiParam::new(Type::Ptr)],
            call_conv: CallConv::C,
            variadic: None,
        };
        let calloc_fn = self
            .ctx
            .get_or_declare_func(self.module, "calloc", calloc_sig, Linkage::Import, Visibility::Default);
        let one64 = self.b.iconst(Type::I64, 1);
        let sz = self.b.iconst(Type::I64, inner_size.max(1) as u128);
        let ptr = self.b.call(calloc_fn, &[one64, sz], &[Type::Ptr])[0];
        self.b.store(MemFlags::aligned(8), one64, ptr, strong_off as i32);
        self.b.store(MemFlags::aligned(8), one64, ptr, weak_off as i32);
        let data_ptr = self.ptr_add(ptr, data_off);
        if let Some((id_off, _)) = self.field_offset_by_name(inner_ty, "id")? {
            self.b.store(MemFlags::aligned(8), one64, data_ptr, id_off as i32);
        }
        if let Some((os_id_off, os_id_ty)) = self.field_offset_by_name(inner_ty, "os_id")?
            && let Some((once_off, once_ty)) = self.field_offset_by_name(os_id_ty, "once")?
            && let Some((in_off, in_ty)) = self.field_offset_by_name(once_ty, "inner")?
            && let Some((sq_off, _)) = self.field_offset_by_name(in_ty, "state_and_queued")?
        {
            let inc32 = self.b.iconst(Type::I32, 3);
            self.b.store(
                MemFlags::aligned(4),
                inc32,
                data_ptr,
                (os_id_off + once_off + in_off + sq_off) as i32,
            );
        }
        let tlay = self.lay(thread_ty)?;
        let tslot = self.slot(tlay.size.max(1), tlay.align.max(1))?;
        self.b.store(MemFlags::aligned(8), ptr, tslot, (pin_off + arc_rel) as i32);
        self.canonical_owned(tslot, thread_ty).map(Some)
    }

    fn emit_call_std_current_thread(&mut self, thread_ty: Ty, expr: u32) -> R<Option<V>> {
        for cand in ["std::thread::current::current", "std::thread::current"] {
            if let Some(cdef) = self.world.path_def(cand)
                && self.world.ext_mono(cdef, Tys::UNIT).is_some()
            {
                let abi = self.abi_for(cdef, Tys::UNIT, expr)?;
                return self.call_args(&abi, &[], thread_ty).map(Some);
            }
        }
        self.emit_fresh_thread_handle(thread_ty)
    }

    fn emit_call_std_park(&mut self, expr: u32) -> R<()> {
        for cand in ["std::thread::functions::park", "std::thread::park"] {
            if let Some(pdef) = self.world.path_def(cand)
                && self.world.ext_mono(pdef, Tys::UNIT).is_some()
            {
                let abi = self.abi_for(pdef, Tys::UNIT, expr)?;
                let _ = self.call_args(&abi, &[], Tys::UNIT)?;
                return Ok(());
            }
        }
        let yield_sig = Signature {
            params: vec![],
            returns: vec![AbiParam::new(Type::I32)],
            call_conv: CallConv::C,
            variadic: None,
        };
        let sched_yield = self
            .ctx
            .get_or_declare_func(self.module, "sched_yield", yield_sig, Linkage::Import, Visibility::Default);
        let _ = self.b.call(sched_yield, &[], &[Type::I32]);
        Ok(())
    }

    #[inline(never)]
    fn try_lower_thread_scope(&mut self, (f_val, f_ty): (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let scope_ref_opt = match self.world.tys.kind(f_ty) {
            K::Closure => {
                let id = self.world.tys.a(f_ty) as usize;
                self.world.closures.get(id).and_then(|c| c.params.first().copied())
            }
            K::FnPtr => self.world.tys.args_of(f_ty).first().copied(),
            K::FnDef => {
                let fd = self.world.tys.a(f_ty);
                let fargs = Ty(self.world.tys.b(f_ty));
                let list = self.world.tys.args_small(fargs);
                let raw_sig = self.world.def_ty[fd as usize];
                if !raw_sig.is_none() && raw_sig != Tys::ERROR && self.world.tys.kind(raw_sig) == K::FnPtr {
                    let sig_ty = self.world.subst_ty(raw_sig, &list);
                    self.world.tys.args_of(sig_ty).first().copied()
                } else {
                    None
                }
            }
            _ => None,
        };
        let Some(scope_ref_param) = scope_ref_opt else {
            return Ok(None);
        };
        if !self.world.tys.kind(scope_ref_param).is_ref() {
            return Ok(None);
        }
        let scope_ty = self.world.tys.inner(scope_ref_param);
        if self.world.tys.kind(scope_ty) != K::Adt || self.world.path(self.world.tys.a(scope_ty)) != "std::thread::scoped::Scope" {
            return Ok(None);
        }
        let Some((data_off, arc_sd_ty)) = self.field_offset_by_name(scope_ty, "data")? else {
            return Ok(None);
        };
        let Some((sd_ty, _, _, _, sd_data_off, _, _, _)) = self.arc_layout(arc_sd_ty)? else {
            return Ok(None);
        };
        let Some((num_off, _)) = self.field_offset_by_name(sd_ty, "num_running_threads")? else {
            return Ok(None);
        };
        let Some((pan_off, _)) = self.field_offset_by_name(sd_ty, "a_thread_panicked")? else {
            return Ok(None);
        };
        let Some((mt_off, mt_ty)) = self.field_offset_by_name(sd_ty, "main_thread")? else {
            return Ok(None);
        };
        let Some(mt_val) = self.emit_call_std_current_thread(mt_ty, expr)? else {
            return Ok(None);
        };

        let sd_lay = self.lay(sd_ty)?;
        let sd_slot = self.slot(sd_lay.size.max(1), sd_lay.align.max(1))?;
        let zero64 = self.b.iconst(Type::I64, 0);
        let zero8 = self.b.iconst(Type::I8, 0);
        self.b.store(MemFlags::aligned(8), zero64, sd_slot, num_off as i32);
        self.b.store(MemFlags::aligned(1), zero8, sd_slot, pan_off as i32);
        let mt_dst = self.ptr_add(sd_slot, mt_off);
        self.store(Place::Mem(mt_dst, None), mt_val, mt_ty)?;
        let sd_val = self.canonical_owned(sd_slot, sd_ty)?;
        let Some(arc_ptr) = self.emit_arc_alloc_init(arc_sd_ty, sd_val, 1)? else {
            return Ok(None);
        };

        let sc_lay = self.lay(scope_ty)?;
        let sc_slot = self.slot(sc_lay.size.max(1), sc_lay.align.max(1))?;
        self.b.store(MemFlags::aligned(8), arc_ptr, sc_slot, data_off as i32);
        let scope_ref_ty = self.world.tys.reference(scope_ty, false);

        let dest = self.dest(ret_ty)?;
        let catch_pad = self.b.create_block();
        let exc = self.b.append_block_param(catch_pad, Type::Ptr);
        self.b.set_cold(catch_pad);
        self.b.set_catch(catch_pad);
        let wait_ok_bb = self.b.create_block();
        let wait_ok_hdr = self.b.create_block();
        let wait_ok_park = self.b.create_block();
        let check_pan_bb = self.b.create_block();
        let thread_pan_bb = self.b.create_block();
        let done_bb = self.b.create_block();

        let sd_live_ptr = self.ptr_add(arc_ptr, sd_data_off);
        let num_ptr = self.ptr_add(sd_live_ptr, num_off);
        let pan_ptr = self.ptr_add(sd_live_ptr, pan_off);

        let res = self.call_callable_val_with_pad(f_val, f_ty, &[(V::Scalar(sc_slot), scope_ref_ty)], ret_ty, Some(catch_pad), expr)?;
        if !self.dead() {
            if let Some(d) = dest {
                self.store(d, res, ret_ty)?;
            }
            self.b.jump(wait_ok_bb, &[]);
        }

        self.b.switch_to_block(wait_ok_bb);
        self.b.jump(wait_ok_hdr, &[]);
        self.b.switch_to_block(wait_ok_hdr);
        let running = self.b.atomic_load(Type::I64, AtomicOrdering::Acquire, num_ptr);
        let still_running = self.b.icmp(IntCC::Ne, running, zero64);
        self.b.brif(still_running, wait_ok_park, &[], check_pan_bb, &[]);
        self.b.switch_to_block(wait_ok_park);
        self.emit_call_std_park(expr)?;
        if !self.dead() {
            self.b.jump(wait_ok_hdr, &[]);
        }

        self.b.switch_to_block(check_pan_bb);
        let any_pan = self.b.atomic_load(Type::I8, AtomicOrdering::Relaxed, pan_ptr);
        let did_pan = self.b.icmp(IntCC::Ne, any_pan, zero8);
        let outer_pad = self.cleanup_pad()?;
        let sc_data_ptr = self.ptr_add(sc_slot, data_off);
        self.drop_glue(sc_data_ptr, arc_sd_ty, outer_pad)?;
        if !self.dead() {
            self.b.brif(did_pan, thread_pan_bb, &[], done_bb, &[]);
        }

        self.b.switch_to_block(thread_pan_bb);
        self.b.set_cold(thread_pan_bb);
        if let Some(d) = dest
            && self.needs_drop(ret_ty)?
        {
            let da = self.place_addr(d, ret_ty, expr)?;
            let pad = self.cleanup_pad()?;
            self.drop_glue(da, ret_ty, pad)?;
        }
        if !self.dead() {
            self.emit_panic_msg(None, "a scoped thread panicked", expr)?;
        }

        self.b.switch_to_block(catch_pad);
        let wait_err_hdr = self.b.create_block();
        let wait_err_park = self.b.create_block();
        let resume_bb = self.b.create_block();
        self.b.jump(wait_err_hdr, &[]);
        self.b.switch_to_block(wait_err_hdr);
        let run_e = self.b.atomic_load(Type::I64, AtomicOrdering::Acquire, num_ptr);
        let still_e = self.b.icmp(IntCC::Ne, run_e, zero64);
        self.b.brif(still_e, wait_err_park, &[], resume_bb, &[]);
        self.b.switch_to_block(wait_err_park);
        self.emit_call_std_park(expr)?;
        if !self.dead() {
            self.b.jump(wait_err_hdr, &[]);
        }
        self.b.switch_to_block(resume_bb);
        let sc_data_ptr2 = self.ptr_add(sc_slot, data_off);
        self.drop_glue(sc_data_ptr2, arc_sd_ty, None)?;
        if !self.dead() {
            let rsig = Signature {
                params: vec![AbiParam::new(Type::Ptr)],
                returns: vec![],
                call_conv: CallConv::C,
                variadic: None,
            };
            let ur = self
                .ctx
                .get_or_declare_func(self.module, "_Unwind_Resume", rsig, Linkage::Import, Visibility::Default);
            self.b.call(ur, &[exc], &[]);
            self.b.trap();
        }

        self.b.switch_to_block(done_bb);
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    #[inline(never)]
    fn emit_spawn_join_inner(
        &mut self,
        stack_size: Option<Value>,
        scope_ref: Option<(V, Ty)>,
        (f_val, f_ty): (V, Ty),
        handle_ty: Ty,
        expr: u32,
    ) -> R<Option<(Value, V)>> {
        let h_def = self.world.tys.a(handle_ty);
        self.world.load_adt(h_def);
        let (h_lay, h_ftys) = self.field_layout(handle_ty, NONE)?;
        if h_ftys.len() != 1 {
            return Ok(None);
        }
        let ji_ty = h_ftys[0];
        let Some((native_off, native_ty)) = self.field_offset_by_name(ji_ty, "native")? else {
            return Ok(None);
        };
        let Some((tid_rel, _)) = self.field_offset_by_name(native_ty, "id")? else {
            return Ok(None);
        };
        let Some((thread_off, thread_ty)) = self.field_offset_by_name(ji_ty, "thread")? else {
            return Ok(None);
        };
        let Some((packet_off, arc_pkt_ty)) = self.field_offset_by_name(ji_ty, "packet")? else {
            return Ok(None);
        };
        let Some((pkt_ty, _, _, _, pkt_data_off, _, _, _)) = self.arc_layout(arc_pkt_ty)? else {
            return Ok(None);
        };
        let Some((pkt_scope_off, scope_opt_ty)) = self.field_offset_by_name(pkt_ty, "scope")? else {
            return Ok(None);
        };
        let Some((pkt_res_off, res_cell_ty)) = self.field_offset_by_name(pkt_ty, "result")? else {
            return Ok(None);
        };
        let Some((res_val_rel, res_opt_ty)) = self.field_offset_by_name(res_cell_ty, "value")? else {
            return Ok(None);
        };
        if self.world.tys.kind(res_opt_ty) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(res_opt_ty)) {
            return Ok(None);
        }
        let res_opt_def = self.world.tys.a(res_opt_ty);
        let Some(res_some_v) = self.adt_variant_by_name(res_opt_def, "Some") else {
            return Ok(None);
        };
        let Some(res_none_v) = self.adt_variant_by_name(res_opt_def, "None") else {
            return Ok(None);
        };
        let thread_res_ty = self.world.tys.arg(res_opt_ty, 0);

        let scope_opt_def = self.world.tys.a(scope_opt_ty);
        let Some(sc_some_v) = self.adt_variant_by_name(scope_opt_def, "Some") else {
            return Ok(None);
        };
        let Some(sc_none_v) = self.adt_variant_by_name(scope_opt_def, "None") else {
            return Ok(None);
        };
        let scope_opt_val = if let Some((sc_val, sc_ref_ty)) = scope_ref {
            let sc_inner = self.world.tys.inner(sc_ref_ty);
            let Some((sc_data_off, arc_sd_ty)) = self.field_offset_by_name(sc_inner, "data")? else {
                return Ok(None);
            };
            let Some((sd_ty, _, sd_strong_off, _, sd_data_off, _, _, _)) = self.arc_layout(arc_sd_ty)? else {
                return Ok(None);
            };
            let Some((num_off, _)) = self.field_offset_by_name(sd_ty, "num_running_threads")? else {
                return Ok(None);
            };
            let sc_ptr = self.scalar(sc_val, sc_ref_ty)?;
            let arc_sd_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), sc_ptr, sc_data_off as i32);
            let one64 = self.b.iconst(Type::I64, 1);
            let strong_ptr = self.ptr_add(arc_sd_ptr, sd_strong_off);
            let _ = self.b.atomic_rmw(RmwOp::Add, AtomicOrdering::Relaxed, strong_ptr, one64);
            let num_ptr = self.ptr_add(arc_sd_ptr, sd_data_off + num_off);
            let _ = self.b.atomic_rmw(RmwOp::Add, AtomicOrdering::Relaxed, num_ptr, one64);
            self.construct(scope_opt_ty, sc_some_v, &[V::Scalar(arc_sd_ptr)])?
        } else {
            self.construct(scope_opt_ty, sc_none_v, &[])?
        };

        let pkt_lay = self.lay(pkt_ty)?;
        let pkt_slot = self.slot(pkt_lay.size.max(1), pkt_lay.align.max(1))?;
        let ps_dst = self.ptr_add(pkt_slot, pkt_scope_off);
        self.store(Place::Mem(ps_dst, None), scope_opt_val, scope_opt_ty)?;
        let none_res = self.construct(res_opt_ty, res_none_v, &[])?;
        let pr_dst = self.ptr_add(pkt_slot, pkt_res_off + res_val_rel);
        self.store(Place::Mem(pr_dst, None), none_res, res_opt_ty)?;
        let pkt_val = self.canonical_owned(pkt_slot, pkt_ty)?;
        let Some(pkt_arc_ptr) = self.emit_arc_alloc_init(arc_pkt_ty, pkt_val, 2)? else {
            return Ok(None);
        };

        let Some(alloc_fn) = self.alloc_import("__rust_alloc") else {
            return Ok(None);
        };
        let Some(dealloc_fn) = self.alloc_import("__rust_dealloc") else {
            return Ok(None);
        };
        let f_lay = self.lay(f_ty)?;
        let f_align = f_lay.align.max(1) as u64;
        let f_off = (8u64 + f_align - 1) & !(f_align - 1);
        let arg_align = f_align.max(8);
        let arg_size = (f_off + f_lay.size).max(8);
        let arg_sz_v = self.b.iconst(Type::I64, arg_size as u128);
        let arg_al_v = self.b.iconst(Type::I64, arg_align as u128);
        let arg_buf = self.b.call(alloc_fn, &[arg_sz_v, arg_al_v], &[Type::Ptr])[0];
        self.b.store(MemFlags::aligned(8), pkt_arc_ptr, arg_buf, 0);
        if f_lay.size > 0 {
            let f_dst = self.ptr_add(arg_buf, f_off);
            self.store(Place::Mem(f_dst, None), f_val, f_ty)?;
        }

        let thunk_name = format!("__nr_thread_entry_{}_{}_{}", self.module.funcs.len(), f_ty.0, expr);
        let tsig = Signature {
            params: vec![AbiParam::new(Type::Ptr)],
            returns: vec![AbiParam::new(Type::Ptr)],
            call_conv: CallConv::C,
            variadic: None,
        };
        let thunk_id = self
            .ctx
            .get_or_declare_func(self.module, &thunk_name, tsig.clone(), Linkage::Local, Visibility::Default);
        if self.module.funcs[thunk_id.index()].body.is_none() {
            let saved_b = std::mem::replace(&mut self.b, FunctionBuilder::new(&tsig));
            let saved_scopes = std::mem::take(&mut self.scopes);
            let saved_temps = std::mem::take(&mut self.temps);
            let saved_chain = std::mem::take(&mut self.chain_cache);
            let saved_pad = std::mem::take(&mut self.pad_cache);
            let saved_resume = std::mem::replace(&mut self.resume_chain, None);
            let saved_cached = std::mem::replace(&mut self.cached_scope_pad, (u32::MAX, 0, None));

            let entry = self.b.entry_block();
            let raw_arg = self.b.block_params(entry)[0];
            let t_pkt_arc = self.b.load(Type::Ptr, MemFlags::aligned(8), raw_arg, 0);
            let t_f_val = if f_lay.size == 0 {
                V::Zst
            } else {
                let f_src = self.ptr_add(raw_arg, f_off);
                let f_local = self.slot(f_lay.size, f_lay.align.max(1))?;
                let fsz = self.b.iconst(Type::I64, f_lay.size as u128);
                self.b.memcpy(f_local, f_src, fsz);
                self.read(Place::Mem(f_local, None), f_ty)?
            };
            let t_sz = self.b.iconst(Type::I64, arg_size as u128);
            let t_al = self.b.iconst(Type::I64, arg_align as u128);
            self.b.call(dealloc_fn, &[raw_arg, t_sz, t_al], &[]);

            let caught = self.try_lower_catch_unwind(t_f_val, f_ty, thread_res_ty, expr)?;
            let built = if let Some(res_val) = caught {
                let some_res = self.construct(res_opt_ty, res_some_v, &[res_val])?;
                let res_dst = self.ptr_add(t_pkt_arc, pkt_data_off + pkt_res_off + res_val_rel);
                self.store(Place::Mem(res_dst, None), some_res, res_opt_ty)?;
                let arc_slot = self.slot(8, 8)?;
                self.b.store(MemFlags::aligned(8), t_pkt_arc, arc_slot, 0);
                self.drop_glue(arc_slot, arc_pkt_ty, None)?;
                if !self.dead() {
                    let null_p = self.b.iconst(Type::Ptr, 0);
                    self.b.ret(&[null_p]);
                }
                true
            } else {
                false
            };

            let finished_b = std::mem::replace(&mut self.b, saved_b);
            self.scopes = saved_scopes;
            self.temps = saved_temps;
            self.chain_cache = saved_chain;
            self.pad_cache = saved_pad;
            self.resume_chain = saved_resume;
            self.cached_scope_pad = saved_cached;

            if built {
                self.module.funcs[thunk_id.index()].body = Some(finished_b.finish());
            } else {
                return Ok(None);
            }
        }

        let thunk_addr = self.b.func_addr(thunk_id);
        let pthread_create_sig = Signature {
            params: vec![
                AbiParam::new(Type::Ptr),
                AbiParam::new(Type::Ptr),
                AbiParam::new(Type::Ptr),
                AbiParam::new(Type::Ptr),
            ],
            returns: vec![AbiParam::new(Type::I32)],
            call_conv: CallConv::C,
            variadic: None,
        };
        let pthread_create = self.ctx.get_or_declare_func(
            self.module,
            "pthread_create",
            pthread_create_sig,
            Linkage::Import,
            Visibility::Default,
        );
        let tid_slot = self.slot(8, 8)?;
        let zero64 = self.b.iconst(Type::I64, 0);
        self.b.store(MemFlags::aligned(8), zero64, tid_slot, 0);

        let rc = if let Some(ss) = stack_size {
            let attr_slot = self.slot(64, 8)?;
            let init_sig = Signature {
                params: vec![AbiParam::new(Type::Ptr)],
                returns: vec![AbiParam::new(Type::I32)],
                call_conv: CallConv::C,
                variadic: None,
            };
            let attr_init = self.ctx.get_or_declare_func(
                self.module,
                "pthread_attr_init",
                init_sig.clone(),
                Linkage::Import,
                Visibility::Default,
            );
            let attr_destroy =
                self.ctx
                    .get_or_declare_func(self.module, "pthread_attr_destroy", init_sig, Linkage::Import, Visibility::Default);
            let set_ss_sig = Signature {
                params: vec![AbiParam::new(Type::Ptr), AbiParam::new(Type::I64)],
                returns: vec![AbiParam::new(Type::I32)],
                call_conv: CallConv::C,
                variadic: None,
            };
            let attr_setss = self.ctx.get_or_declare_func(
                self.module,
                "pthread_attr_setstacksize",
                set_ss_sig,
                Linkage::Import,
                Visibility::Default,
            );
            let _ = self.b.call(attr_init, &[attr_slot], &[Type::I32]);
            let min_ss = self.b.iconst(Type::I64, 16384);
            let lt_min = self.b.icmp(IntCC::Ult, ss, min_ss);
            let clamped = self.b.select(lt_min, min_ss, ss);
            let _ = self.b.call(attr_setss, &[attr_slot, clamped], &[Type::I32]);
            let rc_v = self
                .b
                .call(pthread_create, &[tid_slot, attr_slot, thunk_addr, arg_buf], &[Type::I32])[0];
            let _ = self.b.call(attr_destroy, &[attr_slot], &[Type::I32]);
            rc_v
        } else {
            let null_p = self.b.iconst(Type::Ptr, 0);
            self.b.call(pthread_create, &[tid_slot, null_p, thunk_addr, arg_buf], &[Type::I32])[0]
        };

        let Some(thread_val) = self.emit_fresh_thread_handle(thread_ty)? else {
            return Ok(None);
        };
        let tid = self.b.load(Type::I64, MemFlags::aligned(8), tid_slot, 0);
        let h_slot = self.slot(h_lay.size.max(1), h_lay.align.max(1))?;
        let ji_addr = self.ptr_add(h_slot, h_lay.offsets[0]);
        self.b.store(MemFlags::aligned(8), tid, ji_addr, (native_off + tid_rel) as i32);
        let th_dst = self.ptr_add(ji_addr, thread_off);
        self.store(Place::Mem(th_dst, None), thread_val, thread_ty)?;
        self.b.store(MemFlags::aligned(8), pkt_arc_ptr, ji_addr, packet_off as i32);
        let h_val = self.canonical_owned(h_slot, handle_ty)?;
        Ok(Some((rc, h_val)))
    }

    fn try_lower_scope_spawn(&mut self, scope_ref: (V, Ty), f: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let Some((rc, handle_val)) = self.emit_spawn_join_inner(None, Some(scope_ref), f, ret_ty, expr)? else {
            return Ok(None);
        };
        let zero32 = self.b.iconst(Type::I32, 0);
        let ok = self.b.icmp(IntCC::Eq, rc, zero32);
        let ok_bb = self.b.create_block();
        let fail_bb = self.b.create_block();
        self.b.brif(ok, ok_bb, &[], fail_bb, &[]);
        self.b.switch_to_block(fail_bb);
        self.b.set_cold(fail_bb);
        self.emit_panic_msg(None, "failed to spawn thread", expr)?;
        self.b.switch_to_block(ok_bb);
        Ok(Some(handle_val))
    }

    fn try_lower_thread_free_spawn(&mut self, f: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let Some((rc, handle_val)) = self.emit_spawn_join_inner(None, None, f, ret_ty, expr)? else {
            return Ok(None);
        };
        let zero32 = self.b.iconst(Type::I32, 0);
        let ok = self.b.icmp(IntCC::Eq, rc, zero32);
        let ok_bb = self.b.create_block();
        let fail_bb = self.b.create_block();
        self.b.brif(ok, ok_bb, &[], fail_bb, &[]);
        self.b.switch_to_block(fail_bb);
        self.b.set_cold(fail_bb);
        self.emit_panic_msg(None, "failed to spawn thread", expr)?;
        self.b.switch_to_block(ok_bb);
        Ok(Some(handle_val))
    }

    #[inline(never)]
    fn try_lower_builder_spawn(
        &mut self,
        (b_val, b_ty): (V, Ty),
        f: (V, Ty),
        scope_ref: Option<(V, Ty)>,
        ret_ty: Ty,
        expr: u32,
    ) -> R<Option<V>> {
        if self.world.tys.kind(ret_ty) != K::Adt
            || self.world.prelude_def("Result", true) != Some(self.world.tys.a(ret_ty))
            || self.world.tys.args_of(ret_ty).len() != 2
        {
            return Ok(None);
        }
        let res_def = self.world.tys.a(ret_ty);
        let handle_ty = self.world.tys.arg(ret_ty, 0);
        let io_err_ty = self.world.tys.arg(ret_ty, 1);
        let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
            return Ok(None);
        };
        let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
            return Ok(None);
        };
        let b_place = self.spill(b_val, b_ty)?;
        let b_addr = self.place_addr(b_place, b_ty, expr)?;
        let stack_size = if let Some((ss_off, ss_opt_ty)) = self.field_offset_by_name(b_ty, "stack_size")?
            && self.world.tys.kind(ss_opt_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ss_opt_ty))
            && let Some(some_v) = self.adt_variant_by_name(self.world.tys.a(ss_opt_ty), "Some")
        {
            let ss_place = Place::Mem(self.ptr_add(b_addr, ss_off), None);
            if let Some(has_ss) = self.variant_test(ss_place, ss_opt_ty, some_v)? {
                let ss_var = self.b.declare_var(Type::I64);
                let default_ss = self.b.iconst(Type::I64, 2 * 1024 * 1024);
                self.b.def_var(ss_var, default_ss);
                let some_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(has_ss, some_bb, &[], done_bb, &[]);
                self.b.switch_to_block(some_bb);
                let fp = self.project_field_any(ss_place, ss_opt_ty, some_v, 0, expr)?;
                let sv = self.read(fp, Tys::USIZE)?;
                let s64 = self.scalar(sv, Tys::USIZE)?;
                self.b.def_var(ss_var, s64);
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(done_bb);
                Some(self.b.use_var(ss_var))
            } else {
                None
            }
        } else {
            None
        };
        if let Some((name_off, name_ty)) = self.field_offset_by_name(b_ty, "name")?
            && self.needs_drop(name_ty)?
        {
            let pad = self.cleanup_pad()?;
            let name_ptr = self.ptr_add(b_addr, name_off);
            self.drop_glue(name_ptr, name_ty, pad)?;
        }
        let Some((rc, handle_val)) = self.emit_spawn_join_inner(stack_size, scope_ref, f, handle_ty, expr)? else {
            return Ok(None);
        };
        let dest = self.dest(ret_ty)?;
        let zero32 = self.b.iconst(Type::I32, 0);
        let ok = self.b.icmp(IntCC::Eq, rc, zero32);
        let ok_bb = self.b.create_block();
        let err_bb = self.b.create_block();
        let join = self.b.create_block();
        self.b.brif(ok, ok_bb, &[], err_bb, &[]);

        self.b.switch_to_block(ok_bb);
        let ok_res = self.construct(ret_ty, ok_v, &[handle_val])?;
        if let Some(d) = dest {
            self.store(d, ok_res, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(err_bb);
        self.b.set_cold(err_bb);
        let io_lay = self.lay(io_err_ty)?;
        if io_lay.size == 8 {
            let rc64 = self.b.cast(CastOp::Zext, Type::I64, rc);
            let sh32 = self.b.iconst(Type::I64, 32);
            let hi = self.b.binary(BinaryOp::Ishl, rc64, sh32);
            let tag_os = self.b.iconst(Type::I64, 2);
            let packed = self.b.binary(BinaryOp::Bor, hi, tag_os);
            let eslot = self.slot(8, 8)?;
            self.b.store(MemFlags::aligned(8), packed, eslot, 0);
            let io_err = self.canonical_owned(eslot, io_err_ty)?;
            let err_res = self.construct(ret_ty, err_v, &[io_err])?;
            if let Some(d) = dest {
                self.store(d, err_res, ret_ty)?;
            }
            self.b.jump(join, &[]);
        } else {
            self.emit_panic_msg(None, "failed to spawn thread", expr)?;
        }

        self.b.switch_to_block(join);
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    #[inline(never)]
    fn try_lower_thread_join(&mut self, (h_val, h_ty): (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let h_def = self.world.tys.a(h_ty);
        self.world.load_adt(h_def);
        let (h_lay, h_ftys) = self.field_layout(h_ty, NONE)?;
        if h_ftys.len() != 1 {
            return Ok(None);
        }
        let ji_ty = h_ftys[0];
        let Some((native_off, native_ty)) = self.field_offset_by_name(ji_ty, "native")? else {
            return Ok(None);
        };
        let Some((tid_rel, _)) = self.field_offset_by_name(native_ty, "id")? else {
            return Ok(None);
        };
        let Some((thread_off, thread_ty)) = self.field_offset_by_name(ji_ty, "thread")? else {
            return Ok(None);
        };
        let Some((packet_off, arc_pkt_ty)) = self.field_offset_by_name(ji_ty, "packet")? else {
            return Ok(None);
        };
        let Some((pkt_ty, _, _, _, pkt_data_off, _, _, _)) = self.arc_layout(arc_pkt_ty)? else {
            return Ok(None);
        };
        let Some((pkt_res_off, res_cell_ty)) = self.field_offset_by_name(pkt_ty, "result")? else {
            return Ok(None);
        };
        let Some((res_val_rel, res_opt_ty)) = self.field_offset_by_name(res_cell_ty, "value")? else {
            return Ok(None);
        };
        if self.world.tys.kind(res_opt_ty) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(res_opt_ty)) {
            return Ok(None);
        }
        let res_opt_def = self.world.tys.a(res_opt_ty);
        let Some(res_some_v) = self.adt_variant_by_name(res_opt_def, "Some") else {
            return Ok(None);
        };
        let Some(res_none_v) = self.adt_variant_by_name(res_opt_def, "None") else {
            return Ok(None);
        };
        if self.world.tys.arg(res_opt_ty, 0) != ret_ty {
            return Ok(None);
        }

        let h_place = self.spill(h_val, h_ty)?;
        let h_addr = self.place_addr(h_place, h_ty, expr)?;
        let ji_addr = self.ptr_add(h_addr, h_lay.offsets[0]);
        let tid = self.b.load(Type::I64, MemFlags::aligned(8), ji_addr, (native_off + tid_rel) as i32);
        let pkt_arc_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), ji_addr, packet_off as i32);

        let pj_sig = Signature {
            params: vec![AbiParam::new(Type::I64), AbiParam::new(Type::Ptr)],
            returns: vec![AbiParam::new(Type::I32)],
            call_conv: CallConv::C,
            variadic: None,
        };
        let pthread_join = self
            .ctx
            .get_or_declare_func(self.module, "pthread_join", pj_sig, Linkage::Import, Visibility::Default);
        let null_p = self.b.iconst(Type::Ptr, 0);
        let _ = self.b.call(pthread_join, &[tid, null_p], &[Type::I32]);

        let th_addr = self.ptr_add(ji_addr, thread_off);
        if self.needs_drop(thread_ty)? {
            let pad = self.cleanup_pad()?;
            self.drop_glue(th_addr, thread_ty, pad)?;
        }

        let res_opt_addr = self.ptr_add(pkt_arc_ptr, pkt_data_off + pkt_res_off + res_val_rel);
        let res_opt_place = Place::Mem(res_opt_addr, None);
        let some_p = self.project_field_any(res_opt_place, res_opt_ty, res_some_v, 0, expr)?;
        let out_val = self.read(some_p, ret_ty)?;
        let dest = self.dest(ret_ty)?;
        if let Some(d) = dest {
            self.store(d, out_val, ret_ty)?;
        }
        let none_v = self.construct(res_opt_ty, res_none_v, &[])?;
        self.store(res_opt_place, none_v, res_opt_ty)?;

        let pkt_slot_addr = self.ptr_add(ji_addr, packet_off);
        let pad = self.cleanup_pad()?;
        self.drop_glue(pkt_slot_addr, arc_pkt_ty, pad)?;

        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    fn atomic_ir_type(&self, ty: Ty) -> Option<Type> {
        match self.world.tys.kind(ty) {
            K::Bool | K::I8 | K::U8 => Some(Type::I8),
            K::I16 | K::U16 => Some(Type::I16),
            K::I32 | K::U32 => Some(Type::I32),
            K::I64 | K::U64 | K::Isize | K::Usize => Some(Type::I64),
            K::Ptr | K::PtrMut => Some(Type::Ptr),
            _ => None,
        }
    }

    fn emit_futex_syscall(&mut self, addr: Value, op: u128, val: Value, timeout: Value) {
        let sys_futex: u128 = if cfg!(target_arch = "aarch64") { 98 } else { 202 };
        let sc_sig = Signature {
            params: vec![
                AbiParam::new(Type::I64),
                AbiParam::new(Type::Ptr),
                AbiParam::new(Type::I32),
                AbiParam::new(Type::I32),
                AbiParam::new(Type::Ptr),
            ],
            returns: vec![AbiParam::new(Type::I64)],
            call_conv: CallConv::C,
            variadic: Some(1),
        };
        let syscall_fn = self
            .ctx
            .get_or_declare_func(self.module, "syscall", sc_sig, Linkage::Import, Visibility::Default);
        let nr = self.b.iconst(Type::I64, sys_futex);
        let op_v = self.b.iconst(Type::I32, op);
        let _ = self.b.call(syscall_fn, &[nr, addr, op_v, val, timeout], &[Type::I64]);
    }

    fn emit_thread_unpark(&mut self, thread_ptr: Value, thread_ty: Ty) -> R<()> {
        if let Some((pin_off, pin_ty)) = self.field_offset_by_name(thread_ty, "inner")?
            && let Some((arc_rel, arc_ty)) = self.field_offset_by_name(pin_ty, "pointer")?
            && let Some((inner_ty, _, _, _, data_off, _, _, _)) = self.arc_layout(arc_ty)?
            && let Some((parker_off, parker_ty)) = self.field_offset_by_name(inner_ty, "parker")?
            && let Some((state_rel, _)) = self.field_offset_by_name(parker_ty, "state")?
        {
            let arc_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), thread_ptr, (pin_off + arc_rel) as i32);
            let st_ptr = self.ptr_add(arc_ptr, data_off + parker_off + state_rel);
            let notified = self.b.iconst(Type::I32, 1);
            let parked = self.b.iconst(Type::I32, u32::MAX as u128);
            let old = self.b.atomic_rmw(RmwOp::Xchg, AtomicOrdering::Release, st_ptr, notified);
            let was_parked = self.b.icmp(IntCC::Eq, old, parked);
            let wake_bb = self.b.create_block();
            let done_bb = self.b.create_block();
            self.b.brif(was_parked, wake_bb, &[], done_bb, &[]);
            self.b.switch_to_block(wake_bb);
            let null_p = self.b.iconst(Type::Ptr, 0);
            self.emit_futex_syscall(st_ptr, 129, notified, null_p);
            self.b.jump(done_bb, &[]);
            self.b.switch_to_block(done_bb);
        }
        Ok(())
    }
}
