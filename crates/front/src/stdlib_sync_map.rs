use super::stdlib::DropState;
use super::{Lower, Place, V};
use crate::ty::{K, Ty, Tys};
use crate::world::NONE;
use crate::world::Repr;
use crate::{Error, R};
use nanorust_ir::{AbiParam, CallConv, FunctionBuilder, Linkage, Signature, Visibility};
use nanorust_ir::{AtomicOrdering, BinaryOp, CastOp, FloatCC, FuncId, IntCC, MemFlags, OverflowOp, RmwOp, Type, Value};
type FsPathArg = (V, Option<(Value, Ty)>);

pub(super) struct RawTableLayout {
    pub(super) elem_ty: Ty,
    pub(super) ctrl_off: u64,
    pub(super) mask_off: u64,
    pub(super) growth_off: u64,
    pub(super) items_off: u64,
}

pub(super) struct RcArcLayout {
    pub(super) elem_ty: Ty,
    pub(super) slice_elem_ty: Option<Ty>,
    pub(super) strong_off: u64,
    pub(super) weak_off: u64,
    pub(super) data_off: u64,
    pub(super) fixed_size: u64,
    pub(super) inner_align: u32,
    pub(super) is_atomic: bool,
    pub(super) is_system: bool,
    pub(super) is_dyn: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum HashMapIterKind {
    MapIter,
    MapIterMut,
    MapKeys,
    MapValues,
    MapValuesMut,
    MapDrain,
    MapIntoIter,
    SetIter,
    SetIntoIter,
}

pub(super) struct HashMapRawIterLayout {
    pub(super) kind: HashMapIterKind,
    pub(super) k_ty: Ty,
    pub(super) v_ty: Ty,
    pub(super) k_off: u64,
    pub(super) v_off: u64,
    pub(super) kv_size: u64,
    pub(super) current_group_off: u64,
    pub(super) current_group_size: u64,
    pub(super) data_off: u64,
    pub(super) next_ctrl_off: u64,
    pub(super) end_off: u64,
    pub(super) items_off: u64,
    pub(super) alloc_off: Option<(u64, Ty)>,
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

const RWLOCK_WRITE_LOCKED: u128 = 0x3fff_ffff;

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
    pub(super) fn is_owned_fd_type(&self, ty: Ty) -> bool {
        self.world.tys.kind(ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(ty)).as_str(),
                "std::fs::File"
                    | "std::io::pipe::PipeReader"
                    | "std::io::pipe::PipeWriter"
                    | "std::os::fd::owned::OwnedFd"
                    | "std::net::tcp::TcpListener"
                    | "std::net::tcp::TcpStream"
                    | "std::net::udp::UdpSocket"
                    | "std::os::unix::net::listener::UnixListener"
                    | "std::os::unix::net::stream::UnixStream"
                    | "std::os::unix::net::datagram::UnixDatagram"
                    | "std::process::ChildStdin"
                    | "std::process::ChildStdout"
                    | "std::process::ChildStderr"
            )
    }

    pub(super) fn field_offset_by_name(&mut self, ty: Ty, field_name: &str) -> R<Option<(u64, Ty)>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if !self.world.load_adt(adt) {
            return Ok(None);
        }
        let (lay, ftys) = self.field_layout(ty, NONE)?;
        let Some(idx) = self.world.def_fields[adt as usize]
            .iter()
            .position(|f| self.world.syms.str(f.name) == field_name)
        else {
            return Ok(None);
        };
        let Some(&off) = lay.offsets.get(idx) else {
            return Ok(None);
        };
        Ok(Some((off, ftys[idx])))
    }

    pub(super) fn emit_rwlock_new(&mut self, ret_ty: Ty, rw: &RwLockOffsets, data: V) -> R<V> {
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
        self.store(Place::Mem(data_ptr, None), data, rw.data_ty)?;
        self.canonical_owned(slot, ret_ty)
    }

    pub(super) fn rwlock_offsets(&mut self, ty: Ty) -> R<Option<RwLockOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "std::sync::poison::rwlock::RwLock" {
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

    pub(super) fn emit_mutex_new(&mut self, ret_ty: Ty, mx: &MutexOffsets, data: V) -> R<V> {
        let lay = self.lay(ret_ty)?;
        let slot = self.slot(lay.size.max(1), lay.align)?;
        let zero32 = self.b.iconst(Type::I32, 0);
        let zero8 = self.b.iconst(Type::I8, 0);
        self.b
            .store(MemFlags::aligned(4), zero32, slot, (mx.inner_off + mx.futex_field_off) as i32);
        self.b.store(MemFlags::aligned(1), zero8, slot, mx.poison_off as i32);
        let data_ptr = self.ptr_add(slot, mx.data_off);
        self.store(Place::Mem(data_ptr, None), data, mx.data_ty)?;
        self.canonical_owned(slot, ret_ty)
    }

    pub(super) fn mutex_offsets(&mut self, ty: Ty) -> R<Option<MutexOffsets>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "std::sync::poison::mutex::Mutex" {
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
        if self.world.path_small(adt) != "hashbrown::raw::RawTable" {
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
        let p = self.world.path_small(def);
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
        if self.world.path_small(adt) != "std::collections::hash::map::HashMap" {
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

    pub(super) fn is_hash_map_or_set(&mut self, ty: Ty) -> R<bool> {
        Ok(self.hash_map_layout(ty)?.is_some() || self.hash_set_layout(ty)?.is_some())
    }

    fn hashmap_occupied_layout(&mut self, ty: Ty) -> R<Option<HashMapOccupiedLayout>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "std::collections::hash::map::OccupiedEntry" {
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
        if self.world.path_small(adt) != "std::collections::hash::map::VacantEntry" {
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

    fn try_lower_hash_extend(&mut self, values: &[(V, Ty)], table: &HashMapLayout, is_map: bool, expr: u32) -> R<Option<V>> {
        let inner_ty = self.world.tys.inner(values[0].1);
        let Some(ins_def) = self.world.ext_methods(inner_ty, "insert", true).first().map(|&(d, _)| d) else {
            return Ok(None);
        };
        let Some(opt_def) = self.world.prelude_def("Option", true) else {
            return Ok(None);
        };
        let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
            return Ok(None);
        };
        let (src, src_ty) = values[1];
        let (iter, it_ty) = if self.iter_item_ty(src_ty)?.is_some() {
            (src, src_ty)
        } else if let Some(tr) = self.world.prelude_def("IntoIterator", true)
            && let Some(into_iter) = self.world.trait_method(tr, "into_iter")
            && let Some(hash) = self.world.def_hash.get(&tr).copied()
            && let Some(ty) = self.world.normalize(hash, src_ty, "IntoIter")
            && self.iter_item_ty(ty)?.is_some()
            && let Some(val) = self.try_lower_std_method(into_iter, &[values[1]], ty, expr)?
        {
            (val, ty)
        } else {
            return Ok(None);
        };
        let Some(item_ty) = self.iter_item_ty(it_ty)? else {
            return Ok(None);
        };
        let by_ref = !is_map
            && self.world.tys.kind(item_ty).is_ref()
            && self.world.tys.inner(item_ty) == table.k_ty
            && self.is_bitwise_copy(table.k_ty);
        if item_ty != (if is_map { table.kv_ty } else { table.k_ty }) && !by_ref {
            return Ok(None);
        }
        let it_place = self.spill(iter, it_ty)?;
        let it_addr = self.place_addr(it_place, it_ty, expr)?;
        let opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
        let hdr = self.b.create_block();
        let body = self.b.create_block();
        let done = self.b.create_block();
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(hdr);
        let Some(next) = self.emit_iter_next(it_addr, it_ty, opt_ty, expr)? else {
            return Ok(None);
        };
        if !self.dead() {
            let np = self.spill(next, opt_ty)?;
            if let Some(c) = self.variant_test(np, opt_ty, some_v)? {
                self.b.brif(c, body, &[], done, &[]);
            } else {
                self.b.jump(body, &[]);
            }
            self.b.switch_to_block(body);
            let item = self.project_field_any(np, opt_ty, some_v, 0, expr)?;
            if is_map {
                let kp = self.project_field(item, item_ty, NONE, 0, expr)?;
                let vp = self.project_field(item, item_ty, NONE, 1, expr)?;
                let key = self.read(kp, table.k_ty)?;
                let value = self.read(vp, table.v_ty)?;
                let args = [values[0], (key, table.k_ty), (value, table.v_ty)];
                let old_ty = self.world.tys.adt(opt_def, &[table.v_ty]);
                let Some(old) = self.try_lower_std_method(ins_def, &args, old_ty, expr)? else {
                    return Ok(None);
                };
                if !self.dead() && self.needs_drop(old_ty)? {
                    let place = self.spill(old, old_ty)?;
                    let addr = self.place_addr(place, old_ty, expr)?;
                    let pad = self.cleanup_pad()?;
                    self.drop_glue(addr, old_ty, pad)?;
                }
            } else {
                let raw = self.read(item, item_ty)?;
                let key = if by_ref {
                    let ptr = self.scalar(raw, item_ty)?;
                    self.read(Place::Mem(ptr, None), table.k_ty)?
                } else {
                    raw
                };
                let args = [values[0], (key, table.k_ty)];
                if self.try_lower_std_method(ins_def, &args, Tys::BOOL, expr)?.is_none() {
                    return Ok(None);
                }
            }
            if !self.dead() {
                self.b.jump(hdr, &[]);
            }
        }
        self.b.switch_to_block(done);
        if self.needs_drop(it_ty)? {
            let pad = self.cleanup_pad()?;
            self.drop_glue(it_addr, it_ty, pad)?;
        }
        Ok(Some(V::Zst))
    }

    pub(super) fn try_lower_hashmap_clone(&mut self, ptr: Value, ty: Ty, clone_def: u32, expr: u32) -> R<Option<V>> {
        let Some(hm) = self.hash_map_layout(ty)?.or(self.hash_set_layout(ty)?) else {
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
        let Some(hm) = self.hash_map_layout(li)?.or(self.hash_set_layout(li)?) else {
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
        let (hm, is_set) = if let Some(map) = self.hash_map_layout(self_ty)? {
            (map, false)
        } else if let Some(set) = self.hash_set_layout(self_ty)? {
            (set, true)
        } else {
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
        let after_key = if is_set { step_bb } else { self.b.create_block() };
        if let Some(cond) = self.variant_test(kp_res, ret_ty, err_v)? {
            self.b.brif(cond, err_k, &[], after_key, &[]);
        } else {
            self.b.jump(after_key, &[]);
        }
        self.b.switch_to_block(err_k);
        if let Some(d) = dest {
            let ev = self.read(kp_res, ret_ty)?;
            self.store(d, ev, ret_ty)?;
        }
        self.b.jump(join, &[]);

        if !is_set {
            self.b.switch_to_block(after_key);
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
            let r_v =
                if let Some(inlined) = self.try_lower_debug_fmt((V::Scalar(vp), v_ref_ty), (fmt_val, fmt_ty), ret_ty, depth + 1, expr)? {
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
        }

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

    pub(super) fn emit_panicking_flag(&mut self, expr: u32) -> R<Value> {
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
        if self.world.tys.kind(err_ty) != K::Adt || self.world.path_small(self.world.tys.a(err_ty)) != "std::sync::poison::PoisonError" {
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
        if let Some(ra) = self.rc_arc_layout(cur_ty)?
            && target == ra.elem_ty
        {
            let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
            if ra.is_dyn {
                let vtable = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 8);
                let (data_ptr, _, _) = self.emit_rc_arc_dyn_data_ptr(inner_ptr, vtable);
                return Ok(Some(V::Pair(data_ptr, vtable)));
            }
            let data_ptr = self.ptr_add(inner_ptr, ra.data_off);
            if ra.slice_elem_ty.is_some() {
                let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, 8);
                return Ok(Some(V::Pair(data_ptr, len)));
            }
            return Ok(Some(V::Scalar(data_ptr)));
        }
        if (self.world.path_small(self.world.tys.a(cur_ty)) == "std::path::PathBuf"
            && self.world.tys.kind(target) == K::Adt
            && self.world.path_small(self.world.tys.a(target)) == "std::path::Path")
            || (self.world.path_small(self.world.tys.a(cur_ty)) == "std::ffi::os_str::OsString"
                && self.world.tys.kind(target) == K::Adt
                && self.world.path_small(self.world.tys.a(target)) == "std::ffi::os_str::OsStr")
        {
            let rty = self.world.tys.reference(cur_ty, false);
            if let Some((ptr, len, elem)) = self.extract_slice_pair(V::Scalar(addr), rty, cur_ty)?
                && elem == Tys::U8
            {
                return Ok(Some(V::Pair(ptr, len)));
            }
        }
        if self.world.path_small(self.world.tys.a(cur_ty)) == "alloc::ffi::c_str::CString"
            && self.world.tys.kind(target) == K::Adt
            && self.world.path_small(self.world.tys.a(target)) == "core::ffi::c_str::CStr"
        {
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, 8);
            return Ok(Some(V::Pair(ptr, len)));
        }
        if matches!(self.world.tys.kind(target), K::Slice | K::Str | K::Dyn) {
            return Ok(None);
        }
        let adt = self.world.tys.a(cur_ty);
        let p = self.world.path_small(adt);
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
        let p = self.world.path_small(def);
        if p == "std::os::fd::owned::OwnedFd" {
            let fd = self.b.load(Type::I32, MemFlags::aligned(4), addr, 0);
            let close_sig = Signature {
                params: vec![AbiParam::new(Type::I32)],
                returns: vec![AbiParam::new(Type::I32)],
                call_conv: CallConv::C,
                variadic: None,
            };
            let close_fn = self
                .ctx
                .get_or_declare_func(self.module, "close", close_sig, Linkage::Import, Visibility::Default);
            let _ = self.b.call(close_fn, &[fd], &[Type::I32]);
            return Ok(true);
        }
        if matches!(
            p.as_str(),
            "alloc::rcs::arc::Arc" | "alloc::sync::Arc" | "alloc::rcs::rc::Rc" | "alloc::rc::Rc"
        ) {
            return self.try_drop_arc(addr, ty, state);
        }
        if matches!(
            p.as_str(),
            "alloc::rcs::arc::Weak" | "alloc::sync::Weak" | "alloc::rcs::rc::Weak" | "alloc::rc::Weak"
        ) {
            return self.try_drop_weak(addr, ty);
        }
        if p == "alloc::collections::vec_deque::drain::Drain" {
            return self.try_drop_vec_deque_drain(addr, ty, state);
        }
        if p == "alloc::ffi::c_str::CString"
            && let Some((in_off, in_ty)) = self.field_offset_by_name(ty, "inner")?
        {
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
                .ext_def_by_path("core::io::error::Custom")
                .or_else(|| self.world.ext_def_by_path("std::io::error::Custom"))
            {
                let custom_ty = self.world.tys.adt(custom_def, &[]);
                let clay = self.lay(custom_ty)?;
                let raw_i = self.b.binary(BinaryOp::Isub, bits, one64);
                let cptr = self.b.cast(CastOp::Bitcast, Type::Ptr, raw_i);
                if let Some((outer_off, _)) = self.field_offset_by_name(custom_ty, "outer_drop")? {
                    let outer = self.b.load(Type::Ptr, MemFlags::aligned(8), cptr, outer_off as i32);
                    let sig = self.module.add_sig(Signature::new(&[Type::Ptr], &[]));
                    if let Some(pad) = state.pad {
                        self.b
                            .invoke(nanorust_ir::Callee::Indirect(sig), &[outer, cptr], &[], (done_bb, &[]), (pad, &[]));
                    } else {
                        self.b.call_indirect(sig, outer, &[cptr], &[]);
                        self.b.jump(done_bb, &[]);
                    }
                    self.b.switch_to_block(done_bb);
                    return Ok(true);
                }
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
        if p == "hashbrown::raw::RawDrain" {
            return self.try_drop_raw_drain(addr, ty, state);
        }
        if p == "hashbrown::raw::RawIntoIter" {
            return self.try_drop_raw_into_iter(addr, ty, state);
        }
        if p == "alloc::io::buffered::bufwriter::BufWriter"
            && let Some((buf_off, buf_ty)) = self.field_offset_by_name(ty, "buf")?
            && let Some((inner_off, inner_ty)) = self.field_offset_by_name(ty, "inner")?
        {
            state.depth += 1;
            if self.needs_drop(buf_ty)? {
                let bp = self.ptr_add(addr, buf_off);
                self.drop_glue_depth(bp, buf_ty, state)?;
            }
            if !self.dead() && self.needs_drop(inner_ty)? {
                let ip = self.ptr_add(addr, inner_off);
                self.drop_glue_depth(ip, inner_ty, state)?;
            }
            state.depth -= 1;
            return Ok(true);
        }
        if matches!(
            p.as_str(),
            "std::sync::mpmc::Sender"
                | "std::sync::mpmc::Receiver"
                | "std::sync::mpsc::Sender"
                | "std::sync::mpsc::SyncSender"
                | "std::sync::mpsc::Receiver"
        ) {
            let is_sender = !p.ends_with("::Receiver");
            return self.try_drop_mpsc_handle(addr, ty, is_sender, state);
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
            let write_locked = self.b.iconst(Type::I32, RWLOCK_WRITE_LOCKED);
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
        if p == "std::sync::reentrant_lock::ReentrantLockGuard" {
            let Some((lock_off, lock_ref_ty)) = self.field_offset_by_name(ty, "lock")? else {
                return Ok(false);
            };
            if !self.world.tys.kind(lock_ref_ty).is_ref() {
                return Ok(false);
            }
            let rlock_ty = self.world.tys.inner(lock_ref_ty);
            let Some((mutex_off, mutex_ty)) = self.field_offset_by_name(rlock_ty, "mutex")? else {
                return Ok(false);
            };
            let Some((owner_off, _)) = self.field_offset_by_name(rlock_ty, "owner")? else {
                return Ok(false);
            };
            let Some((count_off, _)) = self.field_offset_by_name(rlock_ty, "lock_count")? else {
                return Ok(false);
            };
            let Some((futex_off, _)) = self.field_offset_by_name(mutex_ty, "futex")? else {
                return Ok(false);
            };
            let wake_methods = self.world.ext_methods(mutex_ty, "wake", true);
            let Some(&(wake_def, _)) = wake_methods.first() else {
                return Ok(false);
            };
            let wake_abi = self.abi_for(wake_def, Tys::UNIT, 0)?;
            let lock_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, lock_off as i32);
            let cur_count = self.b.load(Type::I32, MemFlags::aligned(4), lock_ptr, count_off as i32);
            let one32 = self.b.iconst(Type::I32, 1);
            let next_count = self.b.binary(BinaryOp::Isub, cur_count, one32);
            self.b.store(MemFlags::aligned(4), next_count, lock_ptr, count_off as i32);
            let zero32 = self.b.iconst(Type::I32, 0);
            let is_zero = self.b.icmp(IntCC::Eq, next_count, zero32);
            let unlock_bb = self.b.create_block();
            let wake_bb = self.b.create_block();
            let done_bb = self.b.create_block();
            self.b.brif(is_zero, unlock_bb, &[], done_bb, &[]);
            self.b.switch_to_block(unlock_bb);
            let owner_ptr = self.ptr_add(lock_ptr, owner_off);
            let zero64 = self.b.iconst(Type::I64, 0);
            self.b.atomic_store(AtomicOrdering::Relaxed, zero64, owner_ptr);
            let mutex_ptr = self.ptr_add(lock_ptr, mutex_off);
            let futex_ptr = self.ptr_add(mutex_ptr, futex_off);
            let two32 = self.b.iconst(Type::I32, 2);
            let old = self.b.atomic_rmw(RmwOp::Xchg, AtomicOrdering::Release, futex_ptr, zero32);
            let contended = self.b.icmp(IntCC::Eq, old, two32);
            self.b.brif(contended, wake_bb, &[], done_bb, &[]);
            self.b.switch_to_block(wake_bb);
            self.b.set_cold(wake_bb);
            if wake_abi.sig.params.len() == 1 && wake_abi.sig.returns.is_empty() {
                let _ = self.b.call(wake_abi.func, &[mutex_ptr], &[]);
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

    pub(super) fn lower_default_of_ty(&mut self, ty: Ty, expr: u32) -> R<Option<V>> {
        let Some(default_trait) = self.world.path_def("core::default::Default") else {
            return Ok(None);
        };
        let Some(default_method) = self.world.trait_method(default_trait, "default") else {
            return Ok(None);
        };
        if let Some(v) = self.try_lower_default_std(ty, default_method, expr)? {
            return Ok(Some(v));
        }
        if let Some((impl_fn, impl_args)) = self.world.resolve_trait_call(default_method, &[ty]) {
            let impl_tuple = self.world.tys.tuple(&impl_args);
            let can_call = !self.world.ext.def_src.contains_key(&impl_fn)
                || self.world.def_node[impl_fn as usize] != NONE
                || self.world.ext_mono(impl_fn, impl_tuple).is_some();
            if can_call {
                let args = self.world.tys.tuple(&[ty]);
                let abi = self.abi_for(default_method, args, expr)?;
                return self.call_args(&abi, &[], ty).map(Some);
            }
        }
        Ok(None)
    }

    fn callable_build_hasher(&mut self, s_ty: Ty) -> Option<(u32, Ty, Ty)> {
        let bh_trait = self.world.path_def("core::hash::BuildHasher")?;
        let method = self.world.trait_method(bh_trait, "build_hasher")?;
        let (impl_fn, impl_args) = self.world.resolve_trait_call(method, &[s_ty])?;
        let args = self.world.tys.tuple(&impl_args);
        if self.world.ext.def_src.contains_key(&impl_fn)
            && self.world.def_node[impl_fn as usize] == NONE
            && self.world.ext_mono(impl_fn, args).is_none()
        {
            return None;
        }
        let raw_sig = self.world.ext_def_ty(impl_fn);
        if raw_sig.is_none() || self.world.tys.kind(raw_sig) != K::FnPtr {
            return None;
        }
        let sig_ty = self.world.subst_ty(raw_sig, &impl_args);
        let sig_ty = self.world.normalize_deep(sig_ty);
        let ret_ty = *self.world.tys.args_of(sig_ty).last()?;
        Some((impl_fn, args, ret_ty))
    }

    fn default_hasher_ty(&mut self) -> Option<Ty> {
        let def = self
            .world
            .path_def("std::hash::DefaultHasher")
            .or_else(|| self.world.ext_def_by_path("std::hash::random::DefaultHasher"))?;
        Some(self.world.tys.adt(def, &[]))
    }

    pub(super) fn is_default_hasher(&self, ty: Ty) -> bool {
        self.world.tys.kind(ty) == K::Adt && self.world.path_eq(self.world.tys.a(ty), "std::hash::random::DefaultHasher")
    }

    fn emit_build_hasher(&mut self, hb_addr: Value, s_ty: Ty, expr: u32) -> R<Option<(Value, Ty)>> {
        if self.world.tys.kind(s_ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(s_ty)).as_str(),
                "std::hash::random::RandomState" | "std::collections::hash::map::RandomState"
            )
            && let Some((k0_off, _)) = self.field_offset_by_name(s_ty, "k0")?
            && let Some((k1_off, _)) = self.field_offset_by_name(s_ty, "k1")?
        {
            let Some(h_ty) = self.default_hasher_ty() else {
                return Ok(None);
            };
            let lay = self.lay(h_ty)?;
            if lay.size < 8 {
                return Ok(None);
            }
            let h_slot = self.slot(lay.size, lay.align.max(8))?;
            let zero = self.b.iconst(Type::I8, 0);
            let size = self.b.iconst(Type::I64, lay.size as u128);
            self.b.memset(h_slot, zero, size);
            let k0 = self.b.load(Type::I64, MemFlags::aligned(8), hb_addr, k0_off as i32);
            let k1 = self.b.load(Type::I64, MemFlags::aligned(8), hb_addr, k1_off as i32);
            let basis = self.b.iconst(Type::I64, 0xcbf29ce484222325);
            let s0 = self.b.binary(BinaryOp::Bxor, k0, k1);
            let seed = self.b.binary(BinaryOp::Bxor, s0, basis);
            self.b.store(MemFlags::aligned(8), seed, h_slot, 0);
            return Ok(Some((h_slot, h_ty)));
        }
        if self.world.tys.kind(s_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(s_ty)) == "core::hash::BuildHasherDefault"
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
        let Some((impl_fn, args, ret_ty)) = self.callable_build_hasher(s_ty) else {
            return Ok(None);
        };
        let abi = self.abi_for(impl_fn, args, expr)?;
        let s_ref = self.world.tys.reference(s_ty, false);
        let h_val = self.call_args(&abi, &[(V::Scalar(hb_addr), s_ref)], ret_ty)?;
        let h_lay = self.lay(ret_ty)?;
        let h_slot = self.slot(h_lay.size.max(1), h_lay.align)?;
        self.store(Place::Mem(h_slot, None), h_val, ret_ty)?;
        Ok(Some((h_slot, ret_ty)))
    }

    fn emit_hasher_write_bytes(&mut self, h_slot: Value, h_ty: Ty, ptr: Value, len: Value, expr: u32) -> R<bool> {
        if self.is_default_hasher(h_ty) {
            let prime = self.b.iconst(Type::I64, 0x100000001b3);
            let zero = self.b.iconst(Type::I64, 0);
            let one = self.b.iconst(Type::I64, 1);
            let idx_var = self.b.declare_var(Type::I64);
            let h_var = self.b.declare_var(Type::I64);
            let h0 = self.b.load(Type::I64, MemFlags::aligned(8), h_slot, 0);
            self.b.def_var(idx_var, zero);
            self.b.def_var(h_var, h0);
            let hdr = self.b.create_block();
            let body = self.b.create_block();
            let done = self.b.create_block();
            self.b.jump(hdr, &[]);
            self.b.switch_to_block(hdr);
            let idx = self.b.use_var(idx_var);
            let more = self.b.icmp(IntCC::Ult, idx, len);
            self.b.brif(more, body, &[], done, &[]);
            self.b.switch_to_block(body);
            let ip = self.b.cast(CastOp::Bitcast, Type::Ptr, idx);
            let bp = self.b.binary(BinaryOp::Iadd, ptr, ip);
            let b8 = self.b.load(Type::I8, MemFlags::aligned(1), bp, 0);
            let b64 = self.b.cast(CastOp::Zext, Type::I64, b8);
            let cur = self.b.use_var(h_var);
            let x = self.b.binary(BinaryOp::Bxor, cur, b64);
            let nh = self.b.binary(BinaryOp::Imul, x, prime);
            self.b.def_var(h_var, nh);
            let nidx = self.b.binary(BinaryOp::Iadd, idx, one);
            self.b.def_var(idx_var, nidx);
            self.b.jump(hdr, &[]);
            self.b.switch_to_block(done);
            let hf = self.b.use_var(h_var);
            self.b.store(MemFlags::aligned(8), hf, h_slot, 0);
            return Ok(true);
        }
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
        if self.is_default_hasher(h_ty) {
            let lay = self.lay(int_ty)?;
            if lay.size <= 8 {
                let raw = self.scalar(val, int_ty)?;
                let v64 = if self.b.body.value_type(raw) == Type::I64 {
                    raw
                } else {
                    self.b.cast(CastOp::Zext, Type::I64, raw)
                };
                let cur = self.b.load(Type::I64, MemFlags::aligned(8), h_slot, 0);
                let x = self.b.binary(BinaryOp::Bxor, cur, v64);
                let prime = self.b.iconst(Type::I64, 0x100000001b3);
                let nh = self.b.binary(BinaryOp::Imul, x, prime);
                self.b.store(MemFlags::aligned(8), nh, h_slot, 0);
                return Ok(true);
            }
            let tmp = self.slot(lay.size.max(1), lay.align)?;
            self.store(Place::Mem(tmp, None), val, int_ty)?;
            let len = self.b.iconst(Type::I64, lay.size as u128);
            return self.emit_hasher_write_bytes(h_slot, h_ty, tmp, len, expr);
        }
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
            if !self.world.ext.def_src.contains_key(&impl_fn)
                || self.world.def_node[impl_fn as usize] != NONE
                || self.world.ext_mono(impl_fn, rargs).is_some()
            {
                let args = self.world.tys.tuple(&[h_ty]);
                let abi = self.abi_for(m, args, expr)?;
                let h_mut = self.world.tys.reference(h_ty, true);
                let _ = self.call_args(&abi, &[(V::Scalar(h_slot), h_mut), (val, int_ty)], Tys::UNIT)?;
                return Ok(true);
            }
            if impl_fn != m {
                return Ok(false);
            }
        }
        let lay = self.lay(int_ty)?;
        let tmp = self.slot(lay.size.max(1), lay.align)?;
        self.store(Place::Mem(tmp, None), val, int_ty)?;
        let len = self.b.iconst(Type::I64, lay.size as u128);
        self.emit_hasher_write_bytes(h_slot, h_ty, tmp, len, expr)
    }

    pub(super) fn emit_hash_value(&mut self, q_val: V, q_ty: Ty, h_slot: Value, h_ty: Ty, expr: u32) -> R<bool> {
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
        if (ik == K::Str || self.is_rc_arc_str(inner))
            && let Some((sptr, slen)) = self.extract_str_ref_bytes(val, ty)?
        {
            if !self.emit_hasher_write_bytes(h_slot, h_ty, sptr, slen, expr)? {
                return Ok(false);
            }
            let sep = self.b.iconst(Type::I8, 0xff);
            return self.emit_hasher_write_int(h_slot, h_ty, V::Scalar(sep), Tys::U8, expr);
        }
        if ik == K::Adt
            && self.world.lang_def("owned_box") == Some(self.world.tys.a(inner))
            && let Some(&box_inner) = self.world.tys.args_of(inner).first()
        {
            let bk = self.world.tys.kind(box_inner);
            let p = self.scalar(val, ty)?;
            if bk == K::Str {
                let sptr = self.b.load(Type::Ptr, MemFlags::aligned(8), p, 0);
                let slen = self.b.load(Type::I64, MemFlags::aligned(8), p, 8);
                if !self.emit_hasher_write_bytes(h_slot, h_ty, sptr, slen, expr)? {
                    return Ok(false);
                }
                let sep = self.b.iconst(Type::I8, 0xff);
                return self.emit_hasher_write_int(h_slot, h_ty, V::Scalar(sep), Tys::U8, expr);
            }
            if bk == K::Slice {
                let sptr = self.b.load(Type::Ptr, MemFlags::aligned(8), p, 0);
                let slen = self.b.load(Type::I64, MemFlags::aligned(8), p, 8);
                let sref = self.world.tys.reference(box_inner, false);
                return self.emit_hash_value(V::Pair(sptr, slen), sref, h_slot, h_ty, expr);
            }
            if bk != K::Dyn {
                let inner_p = self.b.load(Type::Ptr, MemFlags::aligned(8), p, 0);
                let iref = self.world.tys.reference(box_inner, false);
                return self.emit_hash_value(V::Scalar(inner_p), iref, h_slot, h_ty, expr);
            }
        }
        if ik == K::Adt
            && (self.world.prelude_def("String", true) == Some(self.world.tys.a(inner))
                || matches!(
                    self.world.path_small(self.world.tys.a(inner)).as_str(),
                    "std::path::PathBuf" | "std::ffi::os_str::OsString"
                ))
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
        if ik == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(inner)).as_str(),
                "std::path::Path" | "std::ffi::os_str::OsStr"
            )
            && matches!(self.lay(ty)?.repr, Repr::Pair(_, _))
        {
            let (sptr, slen) = self.pair(val, ty)?;
            if !self.emit_hasher_write_bytes(h_slot, h_ty, sptr, slen, expr)? {
                return Ok(false);
            }
            let sep = self.b.iconst(Type::I8, 0xff);
            return self.emit_hasher_write_int(h_slot, h_ty, V::Scalar(sep), Tys::U8, expr);
        }
        if ik == K::Adt && self.world.path_small(self.world.tys.a(inner)) == "std::thread::id::ThreadId" {
            let p = self.scalar(val, ty)?;
            let id = self.b.load(Type::I64, MemFlags::aligned(8), p, 0);
            return self.emit_hasher_write_int(h_slot, h_ty, V::Scalar(id), Ty(K::U64 as u32), expr);
        }
        if ik == K::Adt && self.world.path_small(self.world.tys.a(inner)) == "core::mem::Discriminant" {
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
            && self.world.path_small(self.world.tys.a(inner)) == "alloc::borrow::Cow"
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
        if let Some(hash_method) = self.callable_hash_method(inner, h_ty) {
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
        if ik.is_int() || matches!(ik, K::Bool | K::Char | K::Str) || self.is_rc_arc_str(inner) {
            return Ok(true);
        }
        if ik == K::Slice || ik == K::Array {
            return self.can_hash_inner_ty_depth(self.world.tys.inner(inner), h_ty, depth + 1);
        }
        if ik == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(inner)).as_str(),
                "core::mem::Discriminant" | "std::thread::id::ThreadId"
            )
        {
            return Ok(true);
        }
        if ik == K::Adt && self.world.path_small(self.world.tys.a(inner)) == "alloc::borrow::Cow" {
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
            && (self.world.prelude_def("String", true) == Some(self.world.tys.a(inner))
                || matches!(
                    self.world.path_small(self.world.tys.a(inner)).as_str(),
                    "std::path::PathBuf" | "std::ffi::os_str::OsString"
                ))
            && self.vec_field_offsets(inner)?.is_some()
        {
            return Ok(true);
        }
        if ik == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(inner)).as_str(),
                "std::path::Path" | "std::ffi::os_str::OsStr"
            )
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
        Ok(self.callable_hash_method(inner, h_ty).is_some())
    }

    fn callable_hash_method(&mut self, inner: Ty, h_ty: Ty) -> Option<u32> {
        let hash_trait = self.world.path_def("core::hash::Hash")?;
        let method = self.world.trait_method(hash_trait, "hash")?;
        let (impl_fn, args) = self.world.resolve_trait_call(method, &[inner, h_ty])?;
        if !self.world.ext.def_src.contains_key(&impl_fn) || self.world.def_node[impl_fn as usize] != NONE {
            return Some(method);
        }
        let args = self.world.tys.tuple(&args);
        self.world.ext_mono(impl_fn, args).map(|_| method)
    }

    fn can_compute_hash_ty(&mut self, s_ty: Ty, k_ty: Ty) -> R<bool> {
        let Some(hasher_trait) = self.world.path_def("core::hash::Hasher") else {
            return Ok(false);
        };
        if self.world.trait_method(hasher_trait, "write").is_none() || self.world.trait_method(hasher_trait, "finish").is_none() {
            return Ok(false);
        }
        let h_ty = if self.world.tys.kind(s_ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(s_ty)).as_str(),
                "std::hash::random::RandomState" | "std::collections::hash::map::RandomState"
            ) {
            let Some(hasher) = self.default_hasher_ty() else {
                return Ok(false);
            };
            hasher
        } else if self.world.tys.kind(s_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(s_ty)) == "core::hash::BuildHasherDefault"
            && !self.world.tys.args_of(s_ty).is_empty()
        {
            self.world.tys.arg(s_ty, 0)
        } else {
            let Some((_, _, ret_ty)) = self.callable_build_hasher(s_ty) else {
                return Ok(false);
            };
            ret_ty
        };
        self.can_hash_inner_ty(k_ty, h_ty)
    }

    fn finish_random_hasher(&mut self, h_slot: Value) -> Value {
        let h = self.b.load(Type::I64, MemFlags::aligned(8), h_slot, 0);
        let s33 = self.b.iconst(Type::I64, 33);
        let m = self.b.iconst(Type::I64, 0xff51afd7ed558ccd);
        let r1 = self.b.binary(BinaryOp::Ushr, h, s33);
        let x1 = self.b.binary(BinaryOp::Bxor, h, r1);
        let p1 = self.b.binary(BinaryOp::Imul, x1, m);
        let r2 = self.b.binary(BinaryOp::Ushr, p1, s33);
        self.b.binary(BinaryOp::Bxor, p1, r2)
    }

    fn emit_compute_hash(&mut self, hb_addr: Value, s_ty: Ty, q_val: V, q_ty: Ty, expr: u32) -> R<Option<Value>> {
        let Some((h_slot, h_ty)) = self.emit_build_hasher(hb_addr, s_ty, expr)? else {
            return Ok(None);
        };
        if !self.emit_hash_value(q_val, q_ty, h_slot, h_ty, expr)? {
            return Ok(None);
        }
        if self.is_default_hasher(h_ty) {
            return Ok(Some(self.finish_random_hasher(h_slot)));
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
        if self.needs_drop(h_ty)? {
            let pad = self.cleanup_pad()?;
            self.drop_glue(h_slot, h_ty, pad)?;
        }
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
            && self.world.lang_def("owned_box") == Some(self.world.tys.a(k_ty))
            && let Some(&box_inner) = self.world.tys.args_of(k_ty).first()
            && box_inner == q_inner
        {
            return true;
        }
        if q_inner == Tys::STR && self.is_str_or_string_ty(k_ty) {
            return true;
        }
        if self.world.tys.kind(k_ty) == K::Adt
            && self.world.tys.kind(q_inner) == K::Adt
            && matches!(
                (
                    self.world.path_small(self.world.tys.a(k_ty)).as_str(),
                    self.world.path_small(self.world.tys.a(q_inner)).as_str(),
                ),
                ("std::path::PathBuf", "std::path::Path") | ("std::ffi::os_str::OsString", "std::ffi::os_str::OsStr")
            )
        {
            return true;
        }
        if self.world.tys.kind(k_ty) == K::Adt && self.world.path_small(self.world.tys.a(k_ty)) == "alloc::borrow::Cow" {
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
            && self.world.lang_def("owned_box") == Some(self.world.tys.a(k_ty))
            && let Some(&box_inner) = self.world.tys.args_of(k_ty).first()
            && box_inner == q_inner
        {
            let bk = self.world.tys.kind(box_inner);
            let bref = self.world.tys.reference(box_inner, false);
            if bk == K::Str || bk == K::Slice {
                let sptr = self.b.load(Type::Ptr, MemFlags::aligned(8), k_ptr, 0);
                let slen = self.b.load(Type::I64, MemFlags::aligned(8), k_ptr, 8);
                if let Some(eq_v) = self.try_inline_eq((V::Pair(sptr, slen), bref), (qv, qt), false, expr)? {
                    return self.scalar(eq_v, Tys::BOOL).map(Some);
                }
            } else if bk != K::Dyn {
                let inner_p = self.b.load(Type::Ptr, MemFlags::aligned(8), k_ptr, 0);
                if let Some(eq_v) = self.try_inline_eq((V::Scalar(inner_p), bref), (qv, qt), false, expr)? {
                    return self.scalar(eq_v, Tys::BOOL).map(Some);
                }
            }
        }
        if q_inner == Tys::STR
            && let Some((sptr, slen)) = self.extract_str_ref_bytes(V::Scalar(k_ptr), k_ref_ty)?
        {
            let (qptr, qlen) = self.pair(qv, qt)?;
            return Ok(Some(self.emit_bytes_eq(sptr, slen, qptr, qlen)));
        }
        if self.world.tys.kind(k_ty) == K::Adt
            && self.world.tys.kind(q_inner) == K::Adt
            && matches!(
                (
                    self.world.path_small(self.world.tys.a(k_ty)).as_str(),
                    self.world.path_small(self.world.tys.a(q_inner)).as_str(),
                ),
                ("std::path::PathBuf", "std::path::Path") | ("std::ffi::os_str::OsString", "std::ffi::os_str::OsStr")
            )
            && let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(k_ty)?
        {
            let sptr = self.b.load(Type::Ptr, MemFlags::aligned(8), k_ptr, ptr_off as i32);
            let slen = self.b.load(Type::I64, MemFlags::aligned(8), k_ptr, len_off as i32);
            let (qptr, qlen) = self.pair(qv, qt)?;
            let str_ref_ty = self.world.tys.reference(Tys::STR, false);
            if let Some(eq_v) = self.try_inline_eq((V::Pair(sptr, slen), str_ref_ty), (V::Pair(qptr, qlen), str_ref_ty), false, expr)? {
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
            && self.world.path_small(self.world.tys.a(k_ty)) == "alloc::borrow::Cow"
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
        let idx = self.b.binary(BinaryOp::Band, slot_off, mask);
        let slot_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, idx);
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

    fn local_exact_iter_bounds(&mut self, ty: Ty, exact: u32, len: u32, depth: usize) -> bool {
        const MAX_BOUND_DEPTH: usize = 32;
        if depth >= MAX_BOUND_DEPTH {
            return false;
        }
        for &imp in &*self.world.trait_impls_for_owned(exact, ty) {
            let Some(&pattern) = self.world.impl_self.get(&imp) else { continue };
            let mut binds = Vec::new();
            if !self.world.match_ty(pattern, ty, &mut binds) {
                continue;
            }
            if self.world.proj_bounds.contains_key(&imp) {
                return false;
            }
            let Some(bounds) = self.world.bounds.get(&imp).cloned() else {
                return true;
            };
            for (subject, bound, args) in bounds {
                if self.world.lang_def("sized") == Some(bound) {
                    continue;
                }
                if bound != exact || !args.is_empty() {
                    return false;
                }
                let inner = self.world.subst_ty(subject, &binds);
                if inner.is_none() || self.world.tys.has_param(inner) || self.world.resolve_trait_call(len, &[inner]).is_none() {
                    return false;
                }
                if !self.local_exact_iter_bounds(inner, exact, len, depth + 1) {
                    return false;
                }
            }
            return true;
        }
        false
    }

    fn try_local_exact_iter_len(&mut self, addr: Value, ty: Ty, expr: u32) -> R<Option<Value>> {
        let Some(exact) = self.world.prelude_def("ExactSizeIterator", true) else {
            return Ok(None);
        };
        let Some(len) = self.world.trait_method(exact, "len") else {
            return Ok(None);
        };
        if !self.local_exact_iter_bounds(ty, exact, len, 0) {
            return Ok(None);
        }
        let Some((implementation, args)) = self.world.resolve_trait_call(len, &[ty]) else {
            return Ok(None);
        };
        let receiver = self.world.tys.reference(ty, false);
        let values = [(V::Scalar(addr), receiver)];
        if implementation != len {
            let args = self.world.tys.tuple(&args);
            let abi = self.abi_for(implementation, args, expr)?;
            let value = self.call_args(&abi, &values, Tys::USIZE)?;
            return self.scalar(value, Tys::USIZE).map(Some);
        }
        let Some(hint) = self
            .world
            .prelude_def("Iterator", true)
            .and_then(|tr| self.world.trait_method(tr, "size_hint"))
        else {
            return Ok(None);
        };
        let Some((size_hint, args)) = self.world.resolve_trait_call(hint, &[ty]) else {
            return Ok(None);
        };
        let args = self.world.tys.tuple(&args);
        if size_hint == hint || (self.world.ext.def_src.contains_key(&size_hint) && self.world.ext_mono(size_hint, args).is_none()) {
            return Ok(None);
        }
        let Some(option) = self.world.prelude_def("Option", true) else {
            return Ok(None);
        };
        let Some(some) = self.adt_variant_by_name(option, "Some") else {
            return Ok(None);
        };
        let upper_ty = self.world.tys.adt(option, &[Tys::USIZE]);
        let pair_ty = self.world.tys.tuple(&[Tys::USIZE, upper_ty]);
        let abi = self.abi_for(size_hint, args, expr)?;
        let pair = self.call_args(&abi, &values, pair_ty)?;
        let place = self.spill(pair, pair_ty)?;
        let lo = self.project_field_any(place, pair_ty, NONE, 0, expr)?;
        let hi = self.project_field_any(place, pair_ty, NONE, 1, expr)?;
        let lower = self.read(lo, Tys::USIZE)?;
        let lower = self.scalar(lower, Tys::USIZE)?;
        let present = self
            .variant_test(hi, upper_ty, some)?
            .ok_or(Error::Unsupported("size hint upper bound", expr))?;
        let check = self.b.create_block();
        let fail = self.b.create_block();
        let done = self.b.create_block();
        self.b.brif(present, check, &[], fail, &[]);
        self.b.switch_to_block(check);
        let payload = self.project_field_any(hi, upper_ty, some, 0, expr)?;
        let upper = self.read(payload, Tys::USIZE)?;
        let upper = self.scalar(upper, Tys::USIZE)?;
        let equal = self.b.icmp(IntCC::Eq, lower, upper);
        self.b.brif(equal, done, &[], fail, &[]);
        self.b.switch_to_block(fail);
        self.b.set_cold(fail);
        self.emit_panic_msg(None, "assertion failed: ExactSizeIterator size hint bounds differ", expr)?;
        self.b.switch_to_block(done);
        Ok(Some(lower))
    }

    fn try_emit_exact_iter_len(&mut self, addr: Value, inner: Ty, expr: u32) -> R<Option<Value>> {
        if self.world.tys.kind(inner) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(inner);
        if self.world.lang_def("Range") == Some(adt) && self.world.tys.args_of(inner).len() == 1 {
            let elem = self.world.tys.arg(inner, 0);
            let ek = self.world.tys.kind(elem);
            if ek.is_int()
                && !matches!(ek, K::I64 | K::U64 | K::I128 | K::U128)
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
        if self.empty_iter_item(inner).is_some() {
            return Ok(Some(self.b.iconst(Type::I64, 0)));
        }
        if let Some(once) = self.once_iter_offsets(inner)? {
            let sub = self.ptr_add(addr, once.inner_off);
            return self.try_emit_exact_iter_len(sub, once.inner_ty, expr);
        }
        if let Some(it) = self.option_into_iter_offsets(inner)?
            && let Some(some) = self.adt_variant_by_name(self.world.tys.a(it.opt_ty), "Some")
        {
            let opt = self.ptr_add(addr, it.opt_off);
            let present = self.variant_test(Place::Mem(opt, None), it.opt_ty, some)?;
            return Ok(present.map(|value| self.b.cast(CastOp::Zext, Type::I64, value)));
        }
        if self.vec_deque_iter_offsets(inner)?.is_some() || self.slice_iter_offsets(inner)?.is_some() {
            return self.emit_iter_len(addr, inner).map(Some);
        }
        if let Some(arr) = self.array_into_iter_offsets(inner)? {
            let s = self.b.load(Type::I64, MemFlags::aligned(8), addr, arr.start_off as i32);
            let e = self.b.load(Type::I64, MemFlags::aligned(8), addr, arr.end_off as i32);
            let diff = self.b.binary(BinaryOp::Isub, e, s);
            return Ok(Some(diff));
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
            return self.try_emit_exact_iter_len(sub, m.iter_ty, expr);
        }
        if let Some((iter_off, _, inner_ty)) = self.enumerate_iter_offsets(inner)? {
            let sub = self.ptr_add(addr, iter_off);
            return self.try_emit_exact_iter_len(sub, inner_ty, expr);
        }
        if let Some(rv) = self.rev_iter_offsets(inner)? {
            let sub = self.ptr_add(addr, rv.iter_off);
            return self.try_emit_exact_iter_len(sub, rv.inner_ty, expr);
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
        if let Some(ch) = self.chunks_iter_offsets(inner)? {
            let v_len = self.b.load(Type::I64, MemFlags::aligned(8), addr, (ch.v_off + 8) as i32);
            let cs = self.b.load(Type::I64, MemFlags::aligned(8), addr, ch.cs_off as i32);
            let p = self.world.path_small(adt);
            let is_exact = matches!(
                p.as_str(),
                "core::slice::iter::ChunksExact"
                    | "core::slice::iter::ChunksExactMut"
                    | "core::slice::iter::RChunksExact"
                    | "core::slice::iter::RChunksExactMut"
            );
            let q = self.b.binary(BinaryOp::Udiv, v_len, cs);
            if is_exact {
                return Ok(Some(q));
            }
            let r = self.b.binary(BinaryOp::Urem, v_len, cs);
            let zero = self.b.iconst(Type::I64, 0);
            let one = self.b.iconst(Type::I64, 1);
            let has_rem = self.b.icmp(IntCC::Ne, r, zero);
            let add = self.b.select(has_rem, one, zero);
            return Ok(Some(self.b.binary(BinaryOp::Iadd, q, add)));
        }
        if let Some(il) = self.btree_iter_layout(inner)? {
            let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, il.length_off as i32);
            return Ok(Some(len));
        }
        self.try_local_exact_iter_len(addr, inner, expr)
    }

    fn try_unix_path_result(&mut self, path: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let result = self.world.tys.a(ret_ty);
        let output = self.world.tys.arg(ret_ty, 0);
        let error = self.world.tys.arg(ret_ty, 1);
        let (Some(ok), Some(err)) = (self.adt_variant_by_name(result, "Ok"), self.adt_variant_by_name(result, "Err")) else {
            return Ok(None);
        };
        let (bind, addr_ref) = if self.world.path_eq(self.world.tys.a(output), "std::os::unix::net::addr::SocketAddr") {
            (None, self.world.tys.reference(output, false))
        } else {
            let Some(&(bind, _)) = self.world.ext_methods(output, "bind_addr", false).first() else {
                return Ok(None);
            };
            let signature = self.world.ext_def_ty(bind);
            if signature.is_none() || self.world.tys.kind(signature) != K::FnPtr {
                return Ok(None);
            }
            let &[addr_ref, bound] = self.world.tys.args_of(signature) else {
                return Ok(None);
            };
            if bound != ret_ty {
                return Ok(None);
            }
            (Some(bind), addr_ref)
        };
        let Some(convert) = self.world.ext_def_by_path("std::os::unix::net::addr::sockaddr_un") else {
            return Ok(None);
        };
        let convert_sig = self.world.ext_def_ty(convert);
        if convert_sig.is_none() || self.world.tys.kind(convert_sig) != K::FnPtr {
            return Ok(None);
        }
        let &[path_ref, converted] = self.world.tys.args_of(convert_sig) else {
            return Ok(None);
        };
        if self.world.tys.kind(addr_ref) != K::Ref
            || self.world.tys.kind(path_ref) != K::Ref
            || self.world.tys.kind(self.world.tys.inner(path_ref)) != K::Adt
            || self.world.path_small(self.world.tys.a(self.world.tys.inner(path_ref))) != "std::path::Path"
            || self.world.tys.kind(converted) != K::Adt
            || self.world.tys.a(converted) != result
            || self.world.tys.args_of(converted).len() != 2
            || self.world.tys.arg(converted, 1) != error
        {
            return Ok(None);
        }
        let addr_ty = self.world.tys.inner(addr_ref);
        let payload = self.world.tys.arg(converted, 0);
        if self.world.tys.kind(addr_ty) != K::Adt
            || self.world.path_small(self.world.tys.a(addr_ty)) != "std::os::unix::net::addr::SocketAddr"
        {
            return Ok(None);
        }
        let (_, fields) = self.field_layout(addr_ty, NONE)?;
        let &[raw_ty, len_ty] = &fields[..] else {
            return Ok(None);
        };
        if payload != self.world.tys.tuple(&[raw_ty, len_ty]) {
            return Ok(None);
        }
        let Some((ptr, len, drop_path)) = self.extract_as_bytes_arg(path, expr)? else {
            return Ok(None);
        };
        let Some(value) = self.call_std_non_generic_fn(convert, &[(V::Pair(ptr, len), path_ref)], converted, expr)? else {
            return Ok(None);
        };
        let source = self.spill(value, converted)?;
        let Some(valid) = self.variant_test(source, converted, ok)? else {
            return crate::unsupported("UnixListener address result tag", expr);
        };
        let Some(dest) = self.dest(ret_ty)? else {
            return crate::unsupported("UnixListener bind result layout", expr);
        };
        let success = self.b.create_block();
        let failure = self.b.create_block();
        let join = self.b.create_block();
        self.b.brif(valid, success, &[], failure, &[]);
        self.b.switch_to_block(success);
        let field = self.project_field_any(source, converted, ok, 0, expr)?;
        let raw_field = self.project_field_any(field, payload, NONE, 0, expr)?;
        let len_field = self.project_field_any(field, payload, NONE, 1, expr)?;
        let raw = self.read(raw_field, raw_ty)?;
        let len = self.read(len_field, len_ty)?;
        let socket = self.construct(addr_ty, NONE, &[raw, len])?;
        let value = if let Some(bind) = bind {
            let socket_place = self.spill(socket, addr_ty)?;
            let addr = self.place_addr(socket_place, addr_ty, expr)?;
            self.call_std_non_generic_fn(bind, &[(V::Scalar(addr), addr_ref)], ret_ty, expr)?
                .ok_or(Error::Unsupported("UnixListener bind_addr", expr))?
        } else {
            self.construct(ret_ty, ok, &[socket])?
        };
        self.store(dest, value, ret_ty)?;
        self.b.jump(join, &[]);
        self.b.switch_to_block(failure);
        let field = self.project_field_any(source, converted, err, 0, expr)?;
        let e = self.read(field, error)?;
        let failed = self.construct(ret_ty, err, &[e])?;
        self.store(dest, failed, ret_ty)?;
        self.b.jump(join, &[]);
        self.b.switch_to_block(join);
        self.drop_temp_arg(drop_path)?;
        self.read(dest, ret_ty).map(Some)
    }

    fn socket_addr_inner(&mut self, sys_ty: Ty, operation: &str, has_self: bool) -> Option<u32> {
        let &(method, _) = self.world.ext_methods(sys_ty, operation, has_self).first()?;
        let &(rec_id, parent) = self.world.ext.def_src.get(&method)?;
        let rec = self.world.ext.recs[rec_id as usize];
        let row = (0..rec.defs() as u32).find(|&row| rec.def_parent(row) == parent && rec.def_name(row) == "inner")?;
        self.world.def_for_rec_def(rec_id, row)
    }

    fn try_udp_operation(&mut self, socket: (V, Ty), data: Option<(V, Ty)>, addr: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let socket_ty = self.world.tys.inner(socket.1);
        let (_, fields) = self.field_layout(socket_ty, NONE)?;
        let &[sys_ty] = &fields[..] else {
            return Ok(None);
        };
        let inner = if data.is_some() {
            self.world.ext_methods(sys_ty, "send_to", true).first().map(|&(method, _)| method)
        } else {
            self.socket_addr_inner(sys_ty, "connect", true)
        };
        let Some(inner) = inner else {
            return Ok(None);
        };
        let sig = self.world.ext_def_ty(inner);
        let sys_ref = self.world.tys.reference(sys_ty, false);
        let addr_ref = self.world.tys.reference(addr.1, false);
        if sig.is_none() || self.world.tys.kind(sig) != K::FnPtr {
            return Ok(None);
        }
        let args = self.world.tys.args_of(sig);
        let matches = match data {
            Some((_, bytes)) => args == [sys_ref, bytes, addr_ref, ret_ty],
            None => args == [sys_ref, addr_ref, ret_ty],
        };
        if !matches {
            return Ok(None);
        }
        let socket_ptr = self.scalar(socket.0, socket.1)?;
        let field = self.project_field_any(Place::Mem(socket_ptr, None), socket_ty, NONE, 0, expr)?;
        let sys_ptr = self.place_addr(field, sys_ty, expr)?;
        let place = self.spill(addr.0, addr.1)?;
        let addr_ptr = self.place_addr(place, addr.1, expr)?;
        let recv = (V::Scalar(sys_ptr), sys_ref);
        let dest = (V::Scalar(addr_ptr), addr_ref);
        match data {
            Some(bytes) => self.call_std_non_generic_fn(inner, &[recv, bytes, dest], ret_ty, expr),
            None => self.call_std_non_generic_fn(inner, &[recv, dest], ret_ty, expr),
        }
    }

    fn try_socket_addr(&mut self, operation: &str, (addr, addr_ty): (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let result = self.world.tys.a(ret_ty);
        let (Some(ok), Some(err)) = (self.adt_variant_by_name(result, "Ok"), self.adt_variant_by_name(result, "Err")) else {
            return Ok(None);
        };
        let socket_ty = self.world.tys.arg(ret_ty, 0);
        let err_ty = self.world.tys.arg(ret_ty, 1);
        let (_, fields) = self.field_layout(socket_ty, NONE)?;
        let &[sys_ty] = &fields[..] else {
            return Ok(None);
        };
        let Some(inner) = self.socket_addr_inner(sys_ty, operation, false) else {
            return Ok(None);
        };
        let sig = self.world.ext_def_ty(inner);
        let addr_ref = self.world.tys.reference(addr_ty, false);
        let sys_result = self.world.tys.adt(self.world.tys.a(ret_ty), &[sys_ty, err_ty]);
        if sig.is_none() || self.world.tys.kind(sig) != K::FnPtr || self.world.tys.args_of(sig) != [addr_ref, sys_result] {
            return Ok(None);
        }
        let place = self.spill(addr, addr_ty)?;
        let ptr = self.place_addr(place, addr_ty, expr)?;
        let Some(result) = self.call_std_non_generic_fn(inner, &[(V::Scalar(ptr), addr_ref)], sys_result, expr)? else {
            return Ok(None);
        };
        let src = self.spill(result, sys_result)?;
        let Some(is_ok) = self.variant_test(src, sys_result, ok)? else {
            return crate::unsupported("socket result tag", expr);
        };
        let Some(dest) = self.dest(ret_ty)? else {
            return crate::unsupported("socket result layout", expr);
        };
        let success = self.b.create_block();
        let failure = self.b.create_block();
        let join = self.b.create_block();
        self.b.brif(is_ok, success, &[], failure, &[]);
        for (block, variant, ty) in [(success, ok, sys_ty), (failure, err, err_ty)] {
            self.b.switch_to_block(block);
            let field = self.project_field_any(src, sys_result, variant, 0, expr)?;
            let mut value = self.read(field, ty)?;
            if variant == ok {
                value = self.construct(socket_ty, NONE, &[value])?;
            }
            let out = self.construct(ret_ty, variant, &[value])?;
            self.store(dest, out, ret_ty)?;
            self.b.jump(join, &[]);
        }
        self.b.switch_to_block(join);
        self.read(dest, ret_ty).map(Some)
    }

    fn try_connect_host_port(&mut self, (pair, pair_ty): (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let result = self.world.tys.a(ret_ty);
        let error = self.world.tys.arg(ret_ty, 1);
        let (Some(ok), Some(err)) = (self.adt_variant_by_name(result, "Ok"), self.adt_variant_by_name(result, "Err")) else {
            return Ok(None);
        };
        let Some(trait_def) = self.world.ext_def_by_path("std::net::socket_addr::ToSocketAddrs") else {
            return crate::unsupported("ToSocketAddrs trait", expr);
        };
        let Some((resolve, _)) = self
            .world
            .trait_method(trait_def, "to_socket_addrs")
            .and_then(|method| self.world.resolve_trait_call(method, &[pair_ty]))
        else {
            return crate::unsupported("host and port resolver", expr);
        };
        let sig = self.world.ext_def_ty(resolve);
        if sig.is_none() || self.world.tys.kind(sig) != K::FnPtr {
            return crate::unsupported("host and port resolver signature", expr);
        }
        let &[input, output] = self.world.tys.args_of(sig) else {
            return crate::unsupported("host and port resolver inputs", expr);
        };
        let output = self.world.normalize_deep(output);
        if input != self.world.tys.reference(pair_ty, false)
            || self.world.tys.kind(output) != K::Adt
            || self.world.tys.a(output) != result
            || self.world.tys.args_of(output).len() != 2
            || self.world.tys.arg(output, 1) != error
        {
            return crate::unsupported("host and port resolver types", expr);
        }
        let iter_ty = self.world.tys.arg(output, 0);
        let Some(iter) = self.vec_into_iter_offsets(iter_ty)? else {
            return crate::unsupported("socket address iterator", expr);
        };
        let addr_ty = iter.elem_ty;
        if self.world.tys.kind(addr_ty) != K::Adt || !self.world.path_eq(self.world.tys.a(addr_ty), "core::net::socket_addr::SocketAddr") {
            return crate::unsupported("socket address element", expr);
        }
        let pair_place = self.spill(pair, pair_ty)?;
        let pair_ptr = self.place_addr(pair_place, pair_ty, expr)?;
        let Some(resolved) = self.call_std_non_generic_fn(resolve, &[(V::Scalar(pair_ptr), input)], output, expr)? else {
            return crate::unsupported("host and port resolution", expr);
        };
        let source = self.spill(resolved, output)?;
        let Some(valid) = self.variant_test(source, output, ok)? else {
            return crate::unsupported("socket address result tag", expr);
        };
        let Some(dest) = self.dest(ret_ty)? else {
            return crate::unsupported("TCP connection result layout", expr);
        };
        let init = self.b.create_block();
        let failure = self.b.create_block();
        let next = self.b.create_block();
        let attempt = self.b.create_block();
        let done = self.b.create_block();
        let join = self.b.create_block();
        self.b.brif(valid, init, &[], failure, &[]);
        self.b.switch_to_block(failure);
        let field = self.project_field_any(source, output, err, 0, expr)?;
        let e = self.read(field, error)?;
        let failed = self.construct(ret_ty, err, &[e])?;
        self.store(dest, failed, ret_ty)?;
        self.b.jump(join, &[]);
        self.b.switch_to_block(init);
        let field = self.project_field_any(source, output, ok, 0, expr)?;
        let addresses = self.place_addr(field, iter_ty, expr)?;
        let empty = self.simple_io_error("InvalidInput", expr)?;
        let initial = self.construct(ret_ty, err, &[empty])?;
        self.store(dest, initial, ret_ty)?;
        let cursor = self.b.declare_var(Type::Ptr);
        let first = self.b.load(Type::Ptr, MemFlags::aligned(8), addresses, iter.ptr_off as i32);
        let end = self.b.load(Type::Ptr, MemFlags::aligned(8), addresses, iter.end_off as i32);
        self.b.def_var(cursor, first);
        self.b.jump(next, &[]);
        self.b.switch_to_block(next);
        let ptr = self.b.use_var(cursor);
        let more = self.b.icmp(IntCC::Ne, ptr, end);
        self.b.brif(more, attempt, &[], done, &[]);
        self.b.switch_to_block(attempt);
        let previous = self.project_field_any(dest, ret_ty, err, 0, expr)?;
        let previous_ptr = self.place_addr(previous, error, expr)?;
        let pad = self.cleanup_pad()?;
        self.drop_glue(previous_ptr, error, pad)?;
        let addr = self.read(Place::Mem(ptr, None), addr_ty)?;
        let Some(connection) = self.try_socket_addr("connect", (addr, addr_ty), ret_ty, expr)? else {
            return crate::unsupported("TCP socket connect", expr);
        };
        self.store(dest, connection, ret_ty)?;
        let Some(success) = self.variant_test(dest, ret_ty, ok)? else {
            return crate::unsupported("TCP connection result tag", expr);
        };
        let stride = self.lay(addr_ty)?.size;
        let following = self.ptr_add(ptr, stride);
        self.b.def_var(cursor, following);
        self.b.brif(success, done, &[], next, &[]);
        self.b.switch_to_block(done);
        let pad = self.cleanup_pad()?;
        self.drop_glue(addresses, iter_ty, pad)?;
        self.b.jump(join, &[]);
        self.b.switch_to_block(join);
        self.read(dest, ret_ty).map(Some)
    }

    pub(super) fn try_lower_sync_or_map_call(&mut self, def: u32, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let name = self.world.name(def).to_string();
        if name == "new"
            && values.is_empty()
            && self.world.tys.kind(ret_ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(ret_ty)).as_str(),
                "std::hash::random::RandomState" | "std::collections::hash::map::RandomState"
            )
        {
            return self.lower_default_of_ty(ret_ty, expr);
        }
        if name == "default"
            && values.is_empty()
            && let Some(v) = self.try_lower_default_std(ret_ty, def, expr)?
        {
            return Ok(Some(v));
        }
        if let Some(v) = self.try_lower_btree_call(def, values, ret_ty, expr)? {
            return Ok(Some(v));
        }
        if name == "new_uninit"
            && values.is_empty()
            && let Some(ra) = self.rc_arc_layout(ret_ty)?
            && ra.is_atomic
            && !ra.is_system
            && self.world.tys.kind(ra.elem_ty) == K::Adt
            && self
                .world
                .path_eq(self.world.tys.a(ra.elem_ty), "core::mem::maybe_uninit::MaybeUninit")
            && self.world.tys.args_of(ra.elem_ty).len() == 1
        {
            return Ok(self.alloc_rc_arc_sized(&ra).map(V::Scalar));
        }
        if name == "new" && values.len() == 1 {
            if let Some(rw) = self.rwlock_offsets(ret_ty)?
                && values[0].1 == rw.data_ty
            {
                return self.emit_rwlock_new(ret_ty, &rw, values[0].0).map(Some);
            }
            if let Some(mx) = self.mutex_offsets(ret_ty)?
                && values[0].1 == mx.data_ty
            {
                return self.emit_mutex_new(ret_ty, &mx, values[0].0).map(Some);
            }
            if let Some(ra) = self.rc_arc_layout(ret_ty)?
                && ra.slice_elem_ty.is_none()
                && !ra.is_dyn
                && values[0].1 == ra.elem_ty
                && let Some(v) = self.emit_rc_arc_new_sized(&ra, values[0].0)?
            {
                return Ok(Some(v));
            }
        }
        if name == "default"
            && values.is_empty()
            && let Some(ra) = self.rc_arc_layout(ret_ty)?
            && ra.slice_elem_ty.is_none()
            && !ra.is_dyn
            && let Some(def_val) = self.lower_default_of_ty(ra.elem_ty, expr)?
            && let Some(v) = self.emit_rc_arc_new_sized(&ra, def_val)?
        {
            return Ok(Some(v));
        }
        if name == "clone"
            && values.len() == 1
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.inner(values[0].1) == ret_ty
            && self.rc_arc_layout(ret_ty)?.is_some()
        {
            let ptr = self.scalar(values[0].0, values[0].1)?;
            if let Some(v) = self.try_lower_rc_arc_clone(ptr, ret_ty)? {
                return Ok(Some(v));
            }
        }
        if name == "clone"
            && values.len() == 1
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.inner(values[0].1) == ret_ty
            && self.weak_rc_arc_layout(ret_ty)?.is_some()
        {
            let ptr = self.scalar(values[0].0, values[0].1)?;
            if let Some(v) = self.try_lower_weak_clone(ptr, ret_ty)? {
                return Ok(Some(v));
            }
        }
        if name == "strong_count" && values.len() == 1 && ret_ty == Tys::USIZE && self.world.tys.kind(values[0].1).is_ref() {
            let inner_t = self.world.tys.inner(values[0].1);
            if let Some(ra) = self.rc_arc_layout(inner_t)? {
                let addr = self.scalar(values[0].0, values[0].1)?;
                let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
                let strong_ptr = self.ptr_add(inner_ptr, ra.strong_off);
                let cnt = if ra.is_atomic {
                    self.b.atomic_load(Type::I64, AtomicOrdering::Acquire, strong_ptr)
                } else {
                    self.b.load(Type::I64, MemFlags::aligned(8), strong_ptr, 0)
                };
                return Ok(Some(V::Scalar(cnt)));
            }
            if let Some(ra) = self.weak_rc_arc_layout(inner_t)? {
                let addr = self.scalar(values[0].0, values[0].1)?;
                let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
                let p64 = self.b.cast(CastOp::Bitcast, Type::I64, inner_ptr);
                let max64 = self.b.iconst(Type::I64, u64::MAX as u128);
                let zero64 = self.b.iconst(Type::I64, 0);
                let is_dang = self.b.icmp(IntCC::Eq, p64, max64);
                let res_var = self.b.declare_var(Type::I64);
                self.b.def_var(res_var, zero64);
                let load_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(is_dang, done_bb, &[], load_bb, &[]);
                self.b.switch_to_block(load_bb);
                let strong_ptr = self.ptr_add(inner_ptr, ra.strong_off);
                let cnt = if ra.is_atomic {
                    self.b.atomic_load(Type::I64, AtomicOrdering::Acquire, strong_ptr)
                } else {
                    self.b.load(Type::I64, MemFlags::aligned(8), strong_ptr, 0)
                };
                self.b.def_var(res_var, cnt);
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(done_bb);
                return Ok(Some(V::Scalar(self.b.use_var(res_var))));
            }
        }
        if name == "downgrade"
            && values.len() == 1
            && self.world.tys.kind(values[0].1).is_ref()
            && let Some(ra) = self.rc_arc_layout(self.world.tys.inner(values[0].1))?
            && self.weak_rc_arc_layout(ret_ty)?.is_some()
        {
            let addr = self.scalar(values[0].0, values[0].1)?;
            let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
            let weak_ptr = self.ptr_add(inner_ptr, ra.weak_off);
            let one64 = self.b.iconst(Type::I64, 1);
            if ra.is_atomic {
                let _ = self.b.atomic_rmw(RmwOp::Add, AtomicOrdering::Relaxed, weak_ptr, one64);
            } else {
                let cur = self.b.load(Type::I64, MemFlags::aligned(8), weak_ptr, 0);
                let next = self.b.binary(BinaryOp::Iadd, cur, one64);
                self.b.store(MemFlags::aligned(8), next, weak_ptr, 0);
            }
            if let Some(meta) = self.load_rc_arc_meta(addr, &ra) {
                return Ok(Some(V::Pair(inner_ptr, meta)));
            }
            return Ok(Some(V::Scalar(inner_ptr)));
        }
        if name == "upgrade"
            && values.len() == 1
            && self.world.tys.kind(values[0].1).is_ref()
            && let Some(ra) = self.weak_rc_arc_layout(self.world.tys.inner(values[0].1))?
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
            && let Some(&arc_ty) = self.world.tys.args_of(ret_ty).first()
            && self.rc_arc_layout(arc_ty)?.is_some()
        {
            let opt_def = self.world.tys.a(ret_ty);
            if let (Some(some_v), Some(none_v)) = (self.adt_variant_by_name(opt_def, "Some"), self.adt_variant_by_name(opt_def, "None")) {
                let addr = self.scalar(values[0].0, values[0].1)?;
                let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
                let meta_opt = self.load_rc_arc_meta(addr, &ra);
                let p64 = self.b.cast(CastOp::Bitcast, Type::I64, inner_ptr);
                let max64 = self.b.iconst(Type::I64, u64::MAX as u128);
                let zero64 = self.b.iconst(Type::I64, 0);
                let one64 = self.b.iconst(Type::I64, 1);
                let is_dang = self.b.icmp(IntCC::Eq, p64, max64);
                let dest = self.dest(ret_ty)?;
                let try_bb = self.b.create_block();
                let some_bb = self.b.create_block();
                let none_bb = self.b.create_block();
                let join_bb = self.b.create_block();
                self.b.brif(is_dang, none_bb, &[], try_bb, &[]);
                self.b.switch_to_block(try_bb);
                let strong_ptr = self.ptr_add(inner_ptr, ra.strong_off);
                if ra.is_atomic {
                    let cas_bb = self.b.create_block();
                    let cur0 = self.b.atomic_load(Type::I64, AtomicOrdering::Relaxed, strong_ptr);
                    let cur_var = self.b.declare_var(Type::I64);
                    self.b.def_var(cur_var, cur0);
                    self.b.jump(cas_bb, &[]);
                    self.b.switch_to_block(cas_bb);
                    let cur = self.b.use_var(cur_var);
                    let is_zero = self.b.icmp(IntCC::Eq, cur, zero64);
                    let do_cas = self.b.create_block();
                    self.b.brif(is_zero, none_bb, &[], do_cas, &[]);
                    self.b.switch_to_block(do_cas);
                    let next = self.b.binary(BinaryOp::Iadd, cur, one64);
                    let (old, ok) = self
                        .b
                        .atomic_cas(AtomicOrdering::Acquire, AtomicOrdering::Relaxed, strong_ptr, cur, next);
                    self.b.def_var(cur_var, old);
                    self.b.brif(ok, some_bb, &[], cas_bb, &[]);
                } else {
                    let cur = self.b.load(Type::I64, MemFlags::aligned(8), strong_ptr, 0);
                    let is_zero = self.b.icmp(IntCC::Eq, cur, zero64);
                    let inc_bb = self.b.create_block();
                    self.b.brif(is_zero, none_bb, &[], inc_bb, &[]);
                    self.b.switch_to_block(inc_bb);
                    let next = self.b.binary(BinaryOp::Iadd, cur, one64);
                    self.b.store(MemFlags::aligned(8), next, strong_ptr, 0);
                    self.b.jump(some_bb, &[]);
                }
                self.b.switch_to_block(some_bb);
                let arc_v = match meta_opt {
                    Some(m) => V::Pair(inner_ptr, m),
                    None => V::Scalar(inner_ptr),
                };
                let sv = self.construct(ret_ty, some_v, &[arc_v])?;
                if let Some(d) = dest {
                    self.store(d, sv, ret_ty)?;
                }
                self.b.jump(join_bb, &[]);
                self.b.switch_to_block(none_bb);
                let nv = self.construct(ret_ty, none_v, &[])?;
                if let Some(d) = dest {
                    self.store(d, nv, ret_ty)?;
                }
                self.b.jump(join_bb, &[]);
                self.b.switch_to_block(join_bb);
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }
        if name == "default"
            && values.is_empty()
            && let Some(ra) = self.rc_arc_layout(ret_ty)?
            && !ra.is_dyn
        {
            if ra.slice_elem_ty.is_some() {
                if let Some(alloc_fn) = self.alloc_import("__rust_alloc") {
                    let zero = self.b.iconst(Type::I64, 0);
                    let one = self.b.iconst(Type::I64, 1);
                    let total = self.emit_rc_arc_alloc_size(&ra, zero)?;
                    let align = self.b.iconst(Type::I64, ra.inner_align.max(8) as u128);
                    let raw = self.b.call(alloc_fn, &[total, align], &[Type::Ptr])[0];
                    self.b.store(MemFlags::aligned(8), one, raw, ra.strong_off as i32);
                    self.b.store(MemFlags::aligned(8), one, raw, ra.weak_off as i32);
                    return Ok(Some(V::Pair(raw, zero)));
                }
            } else if let Some(dv) = self.lower_default_of_ty(ra.elem_ty, expr)?
                && let Some(v) = self.emit_rc_arc_new_sized(&ra, dv)?
            {
                return Ok(Some(v));
            }
        }
        if name == "default"
            && values.is_empty()
            && let Some(mx) = self.mutex_offsets(ret_ty)?
            && let Some(dv) = self.lower_default_of_ty(mx.data_ty, expr)?
        {
            if self.dead() {
                return Ok(Some(V::Zst));
            }
            return self.emit_mutex_new(ret_ty, &mx, dv).map(Some);
        }
        if name == "from_bytes"
            && values.len() == 1
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.kind(self.world.tys.inner(values[0].1)) == K::Slice
            && self.world.tys.inner(self.world.tys.inner(values[0].1)) == Tys::U8
            && self.world.tys.kind(ret_ty).is_ref()
            && self.world.tys.kind(self.world.tys.inner(ret_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(ret_ty))) == "std::ffi::os_str::OsStr"
        {
            let (p, l) = self.pair(values[0].0, values[0].1)?;
            return Ok(Some(V::Pair(p, l)));
        }
        if name == "from_size_align"
            && values.len() == 2
            && values[0].1 == Tys::USIZE
            && values[1].1 == Tys::USIZE
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
            && let Some(&ok_ty) = self.world.tys.args_of(ret_ty).first()
            && self.world.tys.kind(ok_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ok_ty)) == "core::alloc::layout::Layout"
        {
            let res_def = self.world.tys.a(ret_ty);
            if let (Some(ok_v), Some(err_v)) = (self.adt_variant_by_name(res_def, "Ok"), self.adt_variant_by_name(res_def, "Err")) {
                let sz = self.scalar(values[0].0, Tys::USIZE)?;
                let al = self.scalar(values[1].0, Tys::USIZE)?;
                let zero = self.b.iconst(Type::I64, 0);
                let one = self.b.iconst(Type::I64, 1);
                let imax = self.b.iconst(Type::I64, isize::MAX as u128);
                let al_nz = self.b.icmp(IntCC::Ne, al, zero);
                let al_m1 = self.b.binary(BinaryOp::Isub, al, one);
                let al_and = self.b.binary(BinaryOp::Band, al, al_m1);
                let al_p2 = self.b.icmp(IntCC::Eq, al_and, zero);
                let max_sz = self.b.binary(BinaryOp::Isub, imax, al_m1);
                let sz_ok = self.b.icmp(IntCC::Ule, sz, max_sz);
                let ok1 = self.b.binary(BinaryOp::Band, al_nz, al_p2);
                let valid = self.b.binary(BinaryOp::Band, ok1, sz_ok);
                let dest = self.dest(ret_ty)?;
                let ok_bb = self.b.create_block();
                let err_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(valid, ok_bb, &[], err_bb, &[]);
                self.b.switch_to_block(ok_bb);
                let ok_lay = self.lay(ok_ty)?;
                let size_off = self.field_offset_by_name(ok_ty, "size")?.map_or(0, |(o, _)| o);
                let align_off = self.field_offset_by_name(ok_ty, "align")?.map_or(8, |(o, _)| o);
                let lslot = self.slot(ok_lay.size.max(16), ok_lay.align.max(8))?;
                self.b.store(MemFlags::aligned(8), sz, lslot, size_off as i32);
                self.b.store(MemFlags::aligned(8), al, lslot, align_off as i32);
                let lv = self.canonical_owned(lslot, ok_ty)?;
                let ov = self.construct(ret_ty, ok_v, &[lv])?;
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
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }
        if matches!(name.as_str(), "size" | "align") && values.len() == 1 && ret_ty == Tys::USIZE {
            let vty = values[0].1;
            let (is_ref, layout_ty) = if self.world.tys.kind(vty).is_ref() {
                (true, self.world.tys.inner(vty))
            } else {
                (false, vty)
            };
            if self.world.tys.kind(layout_ty) == K::Adt
                && self.world.path_small(self.world.tys.a(layout_ty)) == "core::alloc::layout::Layout"
            {
                let la = if is_ref {
                    self.scalar(values[0].0, vty)?
                } else {
                    let lp = self.spill(values[0].0, layout_ty)?;
                    self.place_addr(lp, layout_ty, expr)?
                };
                let (field_name, default_off) = if name == "size" { ("size", 0u64) } else { ("align", 8u64) };
                let off = self.field_offset_by_name(layout_ty, field_name)?.map_or(default_off, |(o, _)| o);
                let val = self.b.load(Type::I64, MemFlags::aligned(8), la, off as i32);
                return Ok(Some(V::Scalar(val)));
            }
        }
        if matches!(name.as_str(), "alloc" | "alloc_zeroed" | "dealloc" | "realloc") && {
            let dp = self.world.path_small(def);
            dp.starts_with("alloc::alloc::") || dp.starts_with("std::alloc::")
        } {
            match name.as_str() {
                "alloc" | "alloc_zeroed"
                    if values.len() == 1
                        && self.world.tys.kind(values[0].1) == K::Adt
                        && self.world.path_small(self.world.tys.a(values[0].1)) == "core::alloc::layout::Layout" =>
                {
                    let sym = if name == "alloc" { "__rust_alloc" } else { "__rust_alloc_zeroed" };
                    if let Some(afn) = self.alloc_import(sym) {
                        let size_off = self.field_offset_by_name(values[0].1, "size")?.map_or(0, |(o, _)| o);
                        let align_off = self.field_offset_by_name(values[0].1, "align")?.map_or(8, |(o, _)| o);
                        let lp = self.spill(values[0].0, values[0].1)?;
                        let la = self.place_addr(lp, values[0].1, expr)?;
                        let sz = self.b.load(Type::I64, MemFlags::aligned(8), la, size_off as i32);
                        let al = self.b.load(Type::I64, MemFlags::aligned(8), la, align_off as i32);
                        let ptr = self.b.call(afn, &[sz, al], &[Type::Ptr])[0];
                        return Ok(Some(V::Scalar(ptr)));
                    }
                }
                "dealloc"
                    if values.len() == 2
                        && ret_ty == Tys::UNIT
                        && self.world.tys.kind(values[1].1) == K::Adt
                        && self.world.path_small(self.world.tys.a(values[1].1)) == "core::alloc::layout::Layout" =>
                {
                    if let Some(dfn) = self.alloc_import("__rust_dealloc") {
                        let size_off = self.field_offset_by_name(values[1].1, "size")?.map_or(0, |(o, _)| o);
                        let align_off = self.field_offset_by_name(values[1].1, "align")?.map_or(8, |(o, _)| o);
                        let ptr = self.scalar(values[0].0, values[0].1)?;
                        let lp = self.spill(values[1].0, values[1].1)?;
                        let la = self.place_addr(lp, values[1].1, expr)?;
                        let sz = self.b.load(Type::I64, MemFlags::aligned(8), la, size_off as i32);
                        let al = self.b.load(Type::I64, MemFlags::aligned(8), la, align_off as i32);
                        self.b.call(dfn, &[ptr, sz, al], &[]);
                        return Ok(Some(V::Zst));
                    }
                }
                "realloc"
                    if values.len() == 3
                        && self.world.tys.kind(values[1].1) == K::Adt
                        && self.world.path_small(self.world.tys.a(values[1].1)) == "core::alloc::layout::Layout"
                        && values[2].1 == Tys::USIZE =>
                {
                    if let Some(rfn) = self.alloc_import("__rust_realloc") {
                        let size_off = self.field_offset_by_name(values[1].1, "size")?.map_or(0, |(o, _)| o);
                        let align_off = self.field_offset_by_name(values[1].1, "align")?.map_or(8, |(o, _)| o);
                        let ptr = self.scalar(values[0].0, values[0].1)?;
                        let lp = self.spill(values[1].0, values[1].1)?;
                        let la = self.place_addr(lp, values[1].1, expr)?;
                        let old_sz = self.b.load(Type::I64, MemFlags::aligned(8), la, size_off as i32);
                        let al = self.b.load(Type::I64, MemFlags::aligned(8), la, align_off as i32);
                        let new_sz = self.scalar(values[2].0, Tys::USIZE)?;
                        let nptr = self.b.call(rfn, &[ptr, old_sz, al, new_sz], &[Type::Ptr])[0];
                        return Ok(Some(V::Scalar(nptr)));
                    }
                }
                _ => {}
            }
        }
        if matches!(name.as_str(), "alloc" | "alloc_zeroed" | "dealloc" | "realloc")
            && !values.is_empty()
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.kind(self.world.tys.inner(values[0].1)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(values[0].1))) == "std::alloc::System"
        {
            match name.as_str() {
                "alloc" | "alloc_zeroed" if values.len() == 2 => {
                    let sym = if name == "alloc" { "__rust_alloc" } else { "__rust_alloc_zeroed" };
                    if let Some(afn) = self.alloc_import(sym) {
                        let lp = self.spill(values[1].0, values[1].1)?;
                        let la = self.place_addr(lp, values[1].1, expr)?;
                        let sz = self.b.load(Type::I64, MemFlags::aligned(8), la, 0);
                        let al = self.b.load(Type::I64, MemFlags::aligned(8), la, 8);
                        let ptr = self.b.call(afn, &[sz, al], &[Type::Ptr])[0];
                        return Ok(Some(V::Scalar(ptr)));
                    }
                }
                "dealloc" if values.len() == 3 && ret_ty == Tys::UNIT => {
                    if let Some(dfn) = self.alloc_import("__rust_dealloc") {
                        let ptr = self.scalar(values[1].0, values[1].1)?;
                        let lp = self.spill(values[2].0, values[2].1)?;
                        let la = self.place_addr(lp, values[2].1, expr)?;
                        let sz = self.b.load(Type::I64, MemFlags::aligned(8), la, 0);
                        let al = self.b.load(Type::I64, MemFlags::aligned(8), la, 8);
                        self.b.call(dfn, &[ptr, sz, al], &[]);
                        return Ok(Some(V::Zst));
                    }
                }
                "realloc" if values.len() == 4 => {
                    if let Some(rfn) = self.alloc_import("__rust_realloc") {
                        let ptr = self.scalar(values[1].0, values[1].1)?;
                        let lp = self.spill(values[2].0, values[2].1)?;
                        let la = self.place_addr(lp, values[2].1, expr)?;
                        let old_sz = self.b.load(Type::I64, MemFlags::aligned(8), la, 0);
                        let al = self.b.load(Type::I64, MemFlags::aligned(8), la, 8);
                        let new_sz = self.scalar(values[3].0, Tys::USIZE)?;
                        let nptr = self.b.call(rfn, &[ptr, old_sz, al, new_sz], &[Type::Ptr])[0];
                        return Ok(Some(V::Scalar(nptr)));
                    }
                }
                _ => {}
            }
        }
        if name == "pipe"
            && values.is_empty()
            && self.world.path_small(def).starts_with("std::io::pipe::")
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty).len() == 2
        {
            let res_def = self.world.tys.a(ret_ty);
            let ok_ty = self.world.tys.arg(ret_ty, 0);
            let err_ty = self.world.tys.arg(ret_ty, 1);
            if self.world.tys.kind(ok_ty) == K::Tuple
                && self.world.tys.args_of(ok_ty).len() == 2
                && let (Some(ok_v), Some(err_v)) = (self.adt_variant_by_name(res_def, "Ok"), self.adt_variant_by_name(res_def, "Err"))
            {
                let r_ty = self.world.tys.arg(ok_ty, 0);
                let w_ty = self.world.tys.arg(ok_ty, 1);
                if self.lay(r_ty)?.size == 4 && self.lay(w_ty)?.size == 4 {
                    let pipe2_fn = self.ctx.get_or_declare_func(
                        self.module,
                        "pipe2",
                        Signature::new(&[Type::Ptr, Type::I32], &[Type::I32]),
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
                    let fds = self.slot(8, 4)?;
                    let cloexec = self.b.iconst(Type::I32, 0x80000);
                    let rc = self.b.call(pipe2_fn, &[fds, cloexec], &[Type::I32])[0];
                    let z32 = self.b.iconst(Type::I32, 0);
                    let ok_cond = self.b.icmp(IntCC::Eq, rc, z32);
                    let dest = self.dest(ret_ty)?;
                    let ok_bb = self.b.create_block();
                    let err_bb = self.b.create_block();
                    let join = self.b.create_block();
                    self.b.brif(ok_cond, ok_bb, &[], err_bb, &[]);
                    self.b.switch_to_block(ok_bb);
                    let rfd = self.b.load(Type::I32, MemFlags::aligned(4), fds, 0);
                    let wfd = self.b.load(Type::I32, MemFlags::aligned(4), fds, 4);
                    let r_slot = self.slot(4, 4)?;
                    let w_slot = self.slot(4, 4)?;
                    self.b.store(MemFlags::aligned(4), rfd, r_slot, 0);
                    self.b.store(MemFlags::aligned(4), wfd, w_slot, 0);
                    let rv = self.canonical_owned(r_slot, r_ty)?;
                    let wv = self.canonical_owned(w_slot, w_ty)?;
                    let tup = self.construct(ok_ty, NONE, &[rv, wv])?;
                    let ok_val = self.construct(ret_ty, ok_v, &[tup])?;
                    if let Some(d) = dest {
                        self.store(d, ok_val, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(err_bb);
                    let ep = self.b.call(errno_fn, &[], &[Type::Ptr])[0];
                    let eno = self.b.load(Type::I32, MemFlags::aligned(4), ep, 0);
                    let eno64 = self.b.cast(CastOp::Zext, Type::I64, eno);
                    let sh32 = self.b.iconst(Type::I64, 32);
                    let tag2 = self.b.iconst(Type::I64, 2);
                    let shifted = self.b.binary(BinaryOp::Ishl, eno64, sh32);
                    let tagged = self.b.binary(BinaryOp::Bor, shifted, tag2);
                    let eptr = self.b.cast(CastOp::Bitcast, Type::Ptr, tagged);
                    let err_val = self.construct(ret_ty, err_v, &[V::Scalar(eptr)])?;
                    let _ = err_ty;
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
        if matches!(name.as_str(), "from" | "into")
            && values.len() == 1
            && self.is_owned_fd_type(values[0].1)
            && self.is_owned_fd_type(ret_ty)
            && self.lay(values[0].1)?.size == 4
            && self.lay(ret_ty)?.size == 4
        {
            let sp = self.spill(values[0].0, values[0].1)?;
            let sa = self.place_addr(sp, values[0].1, expr)?;
            return self.canonical_owned(sa, ret_ty).map(Some);
        }
        if matches!(name.as_str(), "from" | "into")
            && values.len() == 1
            && self.world.tys.kind(values[0].1) == K::Adt
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "std::process::Stdio"
            && matches!(
                self.world.path_small(self.world.tys.a(values[0].1)).as_str(),
                "std::fs::File"
                    | "std::io::pipe::PipeReader"
                    | "std::io::pipe::PipeWriter"
                    | "std::os::fd::owned::OwnedFd"
                    | "std::process::ChildStdin"
                    | "std::process::ChildStdout"
                    | "std::process::ChildStderr"
            )
            && self.lay(values[0].1)?.size == 4
        {
            let stdio_adt = self.world.tys.a(ret_ty);
            self.world.load_adt(stdio_adt);
            let (_, ftys) = self.field_layout(ret_ty, NONE)?;
            if !ftys.is_empty()
                && self.world.tys.kind(ftys[0]) == K::Adt
                && let Some(fd_v) = self.adt_variant_by_name(self.world.tys.a(ftys[0]), "Fd")
            {
                let sp = self.spill(values[0].0, values[0].1)?;
                let sa = self.place_addr(sp, values[0].1, expr)?;
                let raw_fd = self.b.load(Type::I32, MemFlags::aligned(4), sa, 0);
                let inner_v = self.construct(ftys[0], fd_v, &[V::Scalar(raw_fd)])?;
                return self.construct(ret_ty, stdio_adt, &[inner_v]).map(Some);
            }
        }
        if matches!(name.as_str(), "new" | "set_accessed" | "set_modified")
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_eq(self.world.tys.a(ret_ty), "std::fs::FileTimes")
        {
            let (outer, fields) = self.field_layout(ret_ty, NONE)?;
            if fields.len() != 1 || outer.offsets.len() != 1 {
                return Ok(None);
            }
            let inner = fields[0];
            let Some((accessed, option)) = self.field_offset_by_name(inner, "accessed")? else {
                return Ok(None);
            };
            let Some((modified, modified_ty)) = self.field_offset_by_name(inner, "modified")? else {
                return Ok(None);
            };
            if self.world.def_fields[self.world.tys.a(inner) as usize].len() != 2
                || modified_ty != option
                || self.world.tys.kind(option) != K::Adt
                || self.world.prelude_def("Option", true) != Some(self.world.tys.a(option))
            {
                return Ok(None);
            }
            let slot = self.slot(outer.size, outer.align)?;
            let base = self.ptr_add(slot, outer.offsets[0]);
            if name == "new"
                && values.is_empty()
                && let Some(none) = self.adt_variant_by_name(self.world.tys.a(option), "None")
            {
                let empty = self.construct(option, none, &[])?;
                for off in [accessed, modified] {
                    let ptr = self.ptr_add(base, off);
                    self.store(Place::Mem(ptr, None), empty, option)?;
                }
            } else if matches!(name.as_str(), "set_accessed" | "set_modified")
                && values.len() == 2
                && values[0].1 == ret_ty
                && self.world.tys.kind(values[1].1) == K::Adt
                && self.world.path_eq(self.world.tys.a(values[1].1), "std::time::SystemTime")
                && let Some(some) = self.adt_variant_by_name(self.world.tys.a(option), "Some")
            {
                let (time, parts) = self.field_layout(values[1].1, NONE)?;
                if parts.len() != 1 || self.world.tys.args_of(option) != [parts[0]] || time.offsets.as_slice() != [0] {
                    return Ok(None);
                }
                self.store(Place::Mem(slot, None), values[0].0, ret_ty)?;
                let off = if name == "set_accessed" { accessed } else { modified };
                let ptr = self.ptr_add(base, off);
                let time = self.construct(option, some, &[values[1].0])?;
                self.store(Place::Mem(ptr, None), time, option)?;
            } else {
                return Ok(None);
            }
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "new"
            && values.is_empty()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "std::fs::DirBuilder"
        {
            let db_adt = self.world.tys.a(ret_ty);
            self.world.load_adt(db_adt);
            if let Some((in_off, in_ty)) = self.field_offset_by_name(ret_ty, "inner")?
                && let Some((mode_rel, _)) = self.field_offset_by_name(in_ty, "mode")?
            {
                let lay = self.lay(ret_ty)?;
                let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
                let z8 = self.b.iconst(Type::I8, 0);
                let sz = self.b.iconst(Type::I64, lay.size.max(1) as u128);
                self.b.memset(slot, z8, sz);
                let m777 = self.b.iconst(Type::I32, 0o777);
                self.b.store(MemFlags::aligned(4), m777, slot, (in_off + mode_rel) as i32);
                return self.canonical_owned(slot, ret_ty).map(Some);
            }
        }
        if matches!(name.as_str(), "new" | "options")
            && values.is_empty()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "std::fs::OpenOptions"
        {
            let oo_adt = self.world.tys.a(ret_ty);
            self.world.load_adt(oo_adt);
            let (oo_flay, oo_ftys) = self.field_layout(ret_ty, NONE)?;
            if !oo_ftys.is_empty()
                && let Some((mode_rel, _)) = self.field_offset_by_name(oo_ftys[0], "mode")?
            {
                let oo_lay = self.lay(ret_ty)?;
                let oo_a = self.slot(oo_lay.size.max(1), oo_lay.align.max(1))?;
                let zero8 = self.b.iconst(Type::I8, 0);
                let sz_v = self.b.iconst(Type::I64, oo_lay.size.max(1) as u128);
                self.b.memset(oo_a, zero8, sz_v);
                let mode_v = self.b.iconst(Type::I32, 0o666);
                self.b
                    .store(MemFlags::aligned(4), mode_v, oo_a, (oo_flay.offsets[0] + mode_rel) as i32);
                return self.canonical_owned(oo_a, ret_ty).map(Some);
            }
        }
        if name == "from_mode"
            && values.len() == 1
            && self.world.tys.kind(values[0].1) == K::U32
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "std::fs::Permissions"
            && self.lay(ret_ty)?.size == 4
        {
            let mv = self.scalar(values[0].0, Tys::U32)?;
            let slot = self.slot(4, 4)?;
            self.b.store(MemFlags::aligned(4), mv, slot, 0);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "new"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "alloc::io::buffered::bufwriter::BufWriter"
            && let Some((buf_off, buf_ty)) = self.field_offset_by_name(ret_ty, "buf")?
            && let Some((pan_off, _)) = self.field_offset_by_name(ret_ty, "panicked")?
            && let Some((inner_off, inner_ty)) = self.field_offset_by_name(ret_ty, "inner")?
            && inner_ty == values[0].1
            && let Some((ptr_off, cap_off, len_off, _)) = self.vec_field_offsets(buf_ty)?
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            let buf_ptr = self.ptr_add(slot, buf_off);
            let align1 = self.b.iconst(Type::Ptr, 1);
            let zero64 = self.b.iconst(Type::I64, 0);
            let zero8 = self.b.iconst(Type::I8, 0);
            self.b.store(MemFlags::aligned(8), align1, buf_ptr, ptr_off as i32);
            self.b.store(MemFlags::aligned(8), zero64, buf_ptr, cap_off as i32);
            self.b.store(MemFlags::aligned(8), zero64, buf_ptr, len_off as i32);
            self.b.store(MemFlags::aligned(1), zero8, slot, pan_off as i32);
            let ip = self.ptr_add(slot, inner_off);
            self.store(Place::Mem(ip, None), values[0].0, inner_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if matches!(name.as_str(), "new" | "with_capacity")
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "alloc::io::buffered::bufreader::BufReader"
            && let Some((buf_off, buf_ty)) = self.field_offset_by_name(ret_ty, "buf")?
            && let Some((inner_off, inner_ty)) = self.field_offset_by_name(ret_ty, "inner")?
            && let Some((box_rel, _)) = self.field_offset_by_name(buf_ty, "buf")?
            && let Some((pos_rel, _)) = self.field_offset_by_name(buf_ty, "pos")?
            && let Some((filled_rel, _)) = self.field_offset_by_name(buf_ty, "filled")?
            && self.field_offset_by_name(buf_ty, "initialized")?.is_some()
            && let Some(alloc_fn) = self.alloc_import("__rust_alloc")
        {
            let cap_and_inner = if name == "new" && values.len() == 1 && values[0].1 == inner_ty {
                Some((self.b.iconst(Type::I64, 8192), values[0]))
            } else if name == "with_capacity" && values.len() == 2 && values[0].1 == Tys::USIZE && values[1].1 == inner_ty {
                Some((self.scalar(values[0].0, Tys::USIZE)?, values[1]))
            } else {
                None
            };
            if let Some((cap, inner_val)) = cap_and_inner {
                let lay = self.lay(ret_ty)?;
                let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
                let one64 = self.b.iconst(Type::I64, 1);
                let zero64 = self.b.iconst(Type::I64, 0);
                let zero8 = self.b.iconst(Type::I8, 0);
                let buf_size = self.lay(buf_ty)?.size;
                let buf_size = self.b.iconst(Type::I64, buf_size as u128);
                let buf = self.ptr_add(slot, buf_off);
                self.b.memset(buf, zero8, buf_size);
                let allocate = self.b.create_block();
                let ready = self.b.create_block();
                let raw = self.b.append_block_param(ready, Type::Ptr);
                let empty = self.b.icmp(IntCC::Eq, cap, zero64);
                let dangling = self.b.iconst(Type::Ptr, 1);
                self.b.brif(empty, ready, &[dangling], allocate, &[]);
                self.b.switch_to_block(allocate);
                let ptr = self.b.call(alloc_fn, &[cap, one64], &[Type::Ptr])[0];
                let null = self.b.iconst(Type::Ptr, 0);
                let failed = self.b.icmp(IntCC::Eq, ptr, null);
                let oom = self.b.create_block();
                self.b.brif(failed, oom, &[], ready, &[ptr]);
                self.b.switch_to_block(oom);
                self.b.set_cold(oom);
                self.emit_panic_msg(None, "buffer allocation failed", expr)?;
                self.b.switch_to_block(ready);
                let box_off = buf_off + box_rel;
                self.b.store(MemFlags::aligned(8), raw, slot, box_off as i32);
                self.b.store(MemFlags::aligned(8), cap, slot, (box_off + 8) as i32);
                self.b.store(MemFlags::aligned(8), zero64, slot, (buf_off + pos_rel) as i32);
                self.b.store(MemFlags::aligned(8), zero64, slot, (buf_off + filled_rel) as i32);
                self.b.memset(raw, zero8, cap);
                let ip = self.ptr_add(slot, inner_off);
                self.store(Place::Mem(ip, None), inner_val.0, inner_ty)?;
                return self.canonical_owned(slot, ret_ty).map(Some);
            }
        }
        if matches!(name.as_str(), "new" | "default")
            && values.is_empty()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "std::hash::random::DefaultHasher"
        {
            let lay = self.lay(ret_ty)?;
            if lay.size >= 8 {
                let slot = self.slot(lay.size, lay.align.max(8))?;
                let zero8 = self.b.iconst(Type::I8, 0);
                let sz = self.b.iconst(Type::I64, lay.size as u128);
                self.b.memset(slot, zero8, sz);
                let basis = self.b.iconst(Type::I64, 0xcbf29ce484222325);
                self.b.store(MemFlags::aligned(8), basis, slot, 0);
                return self.canonical_owned(slot, ret_ty).map(Some);
            }
        }
        if ((matches!(name.as_str(), "from" | "into") && values.len() == 1) || (name == "new" && values.len() == 2))
            && self.world.tys.kind(values[0].1) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(values[0].1)).as_str(),
                "core::io::error::ErrorKind" | "std::io::error::ErrorKind"
            )
            && self.world.tys.kind(ret_ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(ret_ty)).as_str(),
                "core::io::error::Error" | "std::io::error::Error"
            )
        {
            let kind = self.scalar(values[0].0, values[0].1)?;
            if values.len() == 2 {
                return self.custom_io_error(kind, values[1], expr).map(Some);
            }
            return Ok(Some(self.simple_io_error_value(kind)));
        }
        if name == "new"
            && values.len() == 4
            && values.iter().all(|(_, t)| *t == Tys::U8)
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "core::net::ip_addr::Ipv4Addr"
            && self.lay(ret_ty)?.size == 4
        {
            let slot = self.slot(4, 1)?;
            for (k, (v, _)) in values.iter().enumerate() {
                let b = self.scalar(*v, Tys::U8)?;
                self.b.store(MemFlags::aligned(1), b, slot, k as i32);
            }
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "new"
            && values.len() == 2
            && self.world.tys.kind(values[0].1) == K::Adt
            && self.world.path_small(self.world.tys.a(values[0].1)) == "core::net::ip_addr::Ipv4Addr"
            && values[1].1 == Ty(K::U16 as u32)
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "core::net::socket_addr::SocketAddrV4"
            && let Some((ip_off, _)) = self.field_offset_by_name(ret_ty, "ip")?
            && let Some((port_off, _)) = self.field_offset_by_name(ret_ty, "port")?
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            let ip_p = self.ptr_add(slot, ip_off);
            self.store(Place::Mem(ip_p, None), values[0].0, values[0].1)?;
            let port_v = self.scalar(values[1].0, values[1].1)?;
            self.b.store(MemFlags::aligned(2), port_v, slot, port_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "new"
            && values.len() == 4
            && self.world.tys.kind(values[0].1) == K::Adt
            && self.world.path_small(self.world.tys.a(values[0].1)) == "core::net::ip_addr::Ipv6Addr"
            && values[1].1 == Ty(K::U16 as u32)
            && values[2].1 == Tys::U32
            && values[3].1 == Tys::U32
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "core::net::socket_addr::SocketAddrV6"
            && let Some((ip_off, _)) = self.field_offset_by_name(ret_ty, "ip")?
            && let Some((port_off, _)) = self.field_offset_by_name(ret_ty, "port")?
            && let Some((flow_off, _)) = self.field_offset_by_name(ret_ty, "flowinfo")?
            && let Some((scope_off, _)) = self.field_offset_by_name(ret_ty, "scope_id")?
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            let ip_p = self.ptr_add(slot, ip_off);
            self.store(Place::Mem(ip_p, None), values[0].0, values[0].1)?;
            let port_v = self.scalar(values[1].0, values[1].1)?;
            let flow_v = self.scalar(values[2].0, values[2].1)?;
            let scope_v = self.scalar(values[3].0, values[3].1)?;
            self.b.store(MemFlags::aligned(2), port_v, slot, port_off as i32);
            self.b.store(MemFlags::aligned(4), flow_v, slot, flow_off as i32);
            self.b.store(MemFlags::aligned(4), scope_v, slot, scope_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "new"
            && values.len() == 2
            && self.world.tys.kind(values[0].1) == K::Adt
            && self.world.path_small(self.world.tys.a(values[0].1)) == "core::net::ip_addr::IpAddr"
            && values[1].1 == Ty(K::U16 as u32)
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "core::net::socket_addr::SocketAddr"
        {
            let ip_ty = values[0].1;
            let ip_def = self.world.tys.a(ip_ty);
            let sa_def = self.world.tys.a(ret_ty);
            if let (Some(iv4), Some(iv6), Some(sv4), Some(sv6)) = (
                self.adt_variant_by_name(ip_def, "V4"),
                self.adt_variant_by_name(ip_def, "V6"),
                self.adt_variant_by_name(sa_def, "V4"),
                self.adt_variant_by_name(sa_def, "V6"),
            ) && let (Some(&f4), Some(&f6)) = (
                self.world.def_fields[sv4 as usize].first(),
                self.world.def_fields[sv6 as usize].first(),
            ) {
                let sav4_ty = f4.ty;
                let sav6_ty = f6.ty;
                if let (
                    Some((ip4_off, ip4_ty)),
                    Some((p4_off, _)),
                    Some((ip6_off, ip6_ty)),
                    Some((p6_off, _)),
                    Some((fl_off, _)),
                    Some((sc_off, _)),
                ) = (
                    self.field_offset_by_name(sav4_ty, "ip")?,
                    self.field_offset_by_name(sav4_ty, "port")?,
                    self.field_offset_by_name(sav6_ty, "ip")?,
                    self.field_offset_by_name(sav6_ty, "port")?,
                    self.field_offset_by_name(sav6_ty, "flowinfo")?,
                    self.field_offset_by_name(sav6_ty, "scope_id")?,
                ) {
                    let ip_place = self.spill(values[0].0, ip_ty)?;
                    if let Some(is_v4) = self.variant_test(ip_place, ip_ty, iv4)? {
                        let port_v = self.scalar(values[1].0, values[1].1)?;
                        let dest = self.dest(ret_ty)?;
                        let v4_bb = self.b.create_block();
                        let v6_bb = self.b.create_block();
                        let join_bb = self.b.create_block();
                        self.b.brif(is_v4, v4_bb, &[], v6_bb, &[]);
                        self.b.switch_to_block(v4_bb);
                        let f4p = self.project_field_any(ip_place, ip_ty, iv4, 0, expr)?;
                        let f4v = self.read(f4p, ip4_ty)?;
                        let l4 = self.lay(sav4_ty)?;
                        let s4 = self.slot(l4.size.max(1), l4.align.max(1))?;
                        let s4_ip = self.ptr_add(s4, ip4_off);
                        self.store(Place::Mem(s4_ip, None), f4v, ip4_ty)?;
                        self.b.store(MemFlags::aligned(2), port_v, s4, p4_off as i32);
                        let v4_val = self.canonical_owned(s4, sav4_ty)?;
                        let out4 = self.construct(ret_ty, sv4, &[v4_val])?;
                        if let Some(d) = dest {
                            self.store(d, out4, ret_ty)?;
                        }
                        self.b.jump(join_bb, &[]);
                        self.b.switch_to_block(v6_bb);
                        let f6p = self.project_field_any(ip_place, ip_ty, iv6, 0, expr)?;
                        let f6v = self.read(f6p, ip6_ty)?;
                        let l6 = self.lay(sav6_ty)?;
                        let s6 = self.slot(l6.size.max(1), l6.align.max(1))?;
                        let s6_ip = self.ptr_add(s6, ip6_off);
                        self.store(Place::Mem(s6_ip, None), f6v, ip6_ty)?;
                        self.b.store(MemFlags::aligned(2), port_v, s6, p6_off as i32);
                        let z32 = self.b.iconst(Type::I32, 0);
                        self.b.store(MemFlags::aligned(4), z32, s6, fl_off as i32);
                        self.b.store(MemFlags::aligned(4), z32, s6, sc_off as i32);
                        let v6_val = self.canonical_owned(s6, sav6_ty)?;
                        let out6 = self.construct(ret_ty, sv6, &[v6_val])?;
                        if let Some(d) = dest {
                            self.store(d, out6, ret_ty)?;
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
        }
        if name == "connect"
            && values.len() == 1
            && self.world.tys.kind(values[0].1) == K::Tuple
            && let &[host, port] = self.world.tys.args_of(values[0].1)
            && self.world.tys.kind(host) == K::Ref
            && self.world.tys.inner(host) == Tys::STR
            && port == Ty(K::U16 as u32)
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty).len() == 2
            && self.world.tys.kind(self.world.tys.arg(ret_ty, 0)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.arg(ret_ty, 0))) == "std::net::tcp::TcpStream"
        {
            return self.try_connect_host_port(values[0], ret_ty, expr);
        }
        if matches!(name.as_str(), "bind" | "from_pathname")
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty).len() == 2
            && self.world.tys.kind(self.world.tys.arg(ret_ty, 0)) == K::Adt
            && matches!(
                (
                    name.as_str(),
                    self.world.path_small(self.world.tys.a(self.world.tys.arg(ret_ty, 0))).as_str()
                ),
                ("bind", "std::os::unix::net::listener::UnixListener") | ("from_pathname", "std::os::unix::net::addr::SocketAddr")
            )
        {
            return self.try_unix_path_result(values[0], ret_ty, expr);
        }
        if name == "bind"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty).len() == 2
            && self.world.tys.kind(self.world.tys.arg(ret_ty, 0)) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(self.world.tys.arg(ret_ty, 0))).as_str(),
                "std::net::tcp::TcpListener" | "std::net::udp::UdpSocket"
            )
        {
            let res_def = self.world.tys.a(ret_ty);
            let tl_ty = self.world.tys.arg(ret_ty, 0);
            let err_ty = self.world.tys.arg(ret_ty, 1);
            let (Some(ok_v), Some(err_v)) = (self.adt_variant_by_name(res_def, "Ok"), self.adt_variant_by_name(res_def, "Err")) else {
                return Ok(None);
            };
            if self.world.tys.kind(values[0].1) == K::Adt
                && self.world.path_small(self.world.tys.a(values[0].1)) == "core::net::socket_addr::SocketAddr"
            {
                return self.try_socket_addr("bind", values[0], ret_ty, expr);
            }
            if !self.world.path_eq(self.world.tys.a(tl_ty), "std::net::tcp::TcpListener") {
                return Ok(None);
            }
            if let Some((sp, sl, drop_p)) = self.extract_as_bytes_arg(values[0], expr)? {
                let gai_fn = self.ctx.get_or_declare_func(
                    self.module,
                    "getaddrinfo",
                    Signature::new(&[Type::Ptr, Type::Ptr, Type::Ptr, Type::Ptr], &[Type::I32]),
                    Linkage::Import,
                    Visibility::Default,
                );
                let free_gai_fn = self.ctx.get_or_declare_func(
                    self.module,
                    "freeaddrinfo",
                    Signature::new(&[Type::Ptr], &[]),
                    Linkage::Import,
                    Visibility::Default,
                );
                let sock_fn = self.ctx.get_or_declare_func(
                    self.module,
                    "socket",
                    Signature::new(&[Type::I32, Type::I32, Type::I32], &[Type::I32]),
                    Linkage::Import,
                    Visibility::Default,
                );
                let setsockopt_fn = self.ctx.get_or_declare_func(
                    self.module,
                    "setsockopt",
                    Signature::new(&[Type::I32, Type::I32, Type::I32, Type::Ptr, Type::I32], &[Type::I32]),
                    Linkage::Import,
                    Visibility::Default,
                );
                let bind_fn = self.ctx.get_or_declare_func(
                    self.module,
                    "bind",
                    Signature::new(&[Type::I32, Type::Ptr, Type::I32], &[Type::I32]),
                    Linkage::Import,
                    Visibility::Default,
                );
                let listen_fn = self.ctx.get_or_declare_func(
                    self.module,
                    "listen",
                    Signature::new(&[Type::I32, Type::I32], &[Type::I32]),
                    Linkage::Import,
                    Visibility::Default,
                );
                let close_fn = self.ctx.get_or_declare_func(
                    self.module,
                    "close",
                    Signature::new(&[Type::I32], &[Type::I32]),
                    Linkage::Import,
                    Visibility::Default,
                );
                let host_buf = self.slot(512, 8)?;
                let port_buf = self.slot(32, 8)?;
                let z8 = self.b.iconst(Type::I8, 0);
                let z64 = self.b.iconst(Type::I64, 0);
                let one64 = self.b.iconst(Type::I64, 1);
                let colon8 = self.b.iconst(Type::I8, b':' as u128);
                let idx_var = self.b.declare_var(Type::I64);
                let colon_var = self.b.declare_var(Type::I64);
                let neg1_64 = self.b.iconst(Type::I64, u64::MAX as u128);
                self.b.def_var(idx_var, z64);
                self.b.def_var(colon_var, neg1_64);
                let find_hdr = self.b.create_block();
                let find_body = self.b.create_block();
                let find_done = self.b.create_block();
                self.b.jump(find_hdr, &[]);
                self.b.switch_to_block(find_hdr);
                let fi = self.b.use_var(idx_var);
                let fmore = self.b.icmp(IntCC::Ult, fi, sl);
                self.b.brif(fmore, find_body, &[], find_done, &[]);
                self.b.switch_to_block(find_body);
                let fip = self.b.cast(CastOp::Bitcast, Type::Ptr, fi);
                let fcp = self.b.binary(BinaryOp::Iadd, sp, fip);
                let fch = self.b.load(Type::I8, MemFlags::aligned(1), fcp, 0);
                let is_col = self.b.icmp(IntCC::Eq, fch, colon8);
                let cur_c = self.b.use_var(colon_var);
                let next_c = self.b.select(is_col, fi, cur_c);
                self.b.def_var(colon_var, next_c);
                let nfi = self.b.binary(BinaryOp::Iadd, fi, one64);
                self.b.def_var(idx_var, nfi);
                self.b.jump(find_hdr, &[]);
                self.b.switch_to_block(find_done);
                let col_pos = self.b.use_var(colon_var);
                let no_col = self.b.icmp(IntCC::Eq, col_pos, neg1_64);
                let max_host = self.b.iconst(Type::I64, 511);
                let max_port = self.b.iconst(Type::I64, 31);
                let h_too_big = self.b.icmp(IntCC::Ugt, col_pos, max_host);
                let p_start = self.b.binary(BinaryOp::Iadd, col_pos, one64);
                let p_len = self.b.binary(BinaryOp::Isub, sl, p_start);
                let p_too_big = self.b.icmp(IntCC::Ugt, p_len, max_port);
                let bad_a = self.b.binary(BinaryOp::Bor, no_col, h_too_big);
                let bad_addr = self.b.binary(BinaryOp::Bor, bad_a, p_too_big);
                let dest = self.dest(ret_ty)?;
                let parse_ok = self.b.create_block();
                let fail_bb = self.b.create_block();
                let join_bb = self.b.create_block();
                self.b.brif(bad_addr, fail_bb, &[], parse_ok, &[]);
                self.b.switch_to_block(parse_ok);
                let lb8 = self.b.iconst(Type::I8, b'[' as u128);
                let rb8 = self.b.iconst(Type::I8, b']' as u128);
                let two64 = self.b.iconst(Type::I64, 2);
                let has2 = self.b.icmp(IntCC::Uge, col_pos, two64);
                let c0 = self.b.load(Type::I8, MemFlags::aligned(1), sp, 0);
                let h_last_i = self.b.binary(BinaryOp::Isub, col_pos, one64);
                let h_last_p = self.b.cast(CastOp::Bitcast, Type::Ptr, h_last_i);
                let h_last_a = self.b.binary(BinaryOp::Iadd, sp, h_last_p);
                let c_last = self.b.load(Type::I8, MemFlags::aligned(1), h_last_a, 0);
                let is_lb = self.b.icmp(IntCC::Eq, c0, lb8);
                let is_rb = self.b.icmp(IntCC::Eq, c_last, rb8);
                let b1 = self.b.binary(BinaryOp::Band, has2, is_lb);
                let is_brack = self.b.binary(BinaryOp::Band, b1, is_rb);
                let sp1 = self.ptr_add(sp, 1);
                let h_src = self.b.select(is_brack, sp1, sp);
                let h_len_br = self.b.binary(BinaryOp::Isub, col_pos, two64);
                let h_len = self.b.select(is_brack, h_len_br, col_pos);
                self.b.memcpy(host_buf, h_src, h_len);
                let h_end_p = self.b.cast(CastOp::Bitcast, Type::Ptr, h_len);
                let h_end = self.b.binary(BinaryOp::Iadd, host_buf, h_end_p);
                self.b.store(MemFlags::aligned(1), z8, h_end, 0);
                let ps_p = self.b.cast(CastOp::Bitcast, Type::Ptr, p_start);
                let p_src = self.b.binary(BinaryOp::Iadd, sp, ps_p);
                self.b.memcpy(port_buf, p_src, p_len);
                let p_end_p = self.b.cast(CastOp::Bitcast, Type::Ptr, p_len);
                let p_end = self.b.binary(BinaryOp::Iadd, port_buf, p_end_p);
                self.b.store(MemFlags::aligned(1), z8, p_end, 0);
                let hints = self.slot(48, 8)?;
                let sz48 = self.b.iconst(Type::I64, 48);
                self.b.memset(hints, z8, sz48);
                let sock_stream = self.b.iconst(Type::I32, 1);
                self.b.store(MemFlags::aligned(4), sock_stream, hints, 8);
                let res_ptr_slot = self.slot(8, 8)?;
                let null_p = self.b.iconst(Type::Ptr, 0);
                self.b.store(MemFlags::aligned(8), null_p, res_ptr_slot, 0);
                let gai_rc = self.b.call(gai_fn, &[host_buf, port_buf, hints, res_ptr_slot], &[Type::I32])[0];
                let z32 = self.b.iconst(Type::I32, 0);
                let gai_ok = self.b.icmp(IntCC::Eq, gai_rc, z32);
                let gai_loop_init = self.b.create_block();
                self.b.brif(gai_ok, gai_loop_init, &[], fail_bb, &[]);
                self.b.switch_to_block(gai_loop_init);
                let head = self.b.load(Type::Ptr, MemFlags::aligned(8), res_ptr_slot, 0);
                let cur_var = self.b.declare_var(Type::Ptr);
                let fd_var = self.b.declare_var(Type::I32);
                let neg1_32 = self.b.iconst(Type::I32, u32::MAX as u128);
                self.b.def_var(cur_var, head);
                self.b.def_var(fd_var, neg1_32);
                let ai_hdr = self.b.create_block();
                let ai_body = self.b.create_block();
                let ai_got_fd = self.b.create_block();
                let ai_close_next = self.b.create_block();
                let ai_next = self.b.create_block();
                let ai_done = self.b.create_block();
                self.b.jump(ai_hdr, &[]);
                self.b.switch_to_block(ai_hdr);
                let cur = self.b.use_var(cur_var);
                let has_cur = self.b.icmp(IntCC::Ne, cur, null_p);
                self.b.brif(has_cur, ai_body, &[], ai_done, &[]);
                self.b.switch_to_block(ai_body);
                let fam = self.b.load(Type::I32, MemFlags::aligned(4), cur, 4);
                let stype = self.b.load(Type::I32, MemFlags::aligned(4), cur, 8);
                let proto = self.b.load(Type::I32, MemFlags::aligned(4), cur, 12);
                let cloexec = self.b.iconst(Type::I32, 0x80000);
                let stype_ce = self.b.binary(BinaryOp::Bor, stype, cloexec);
                let sfd = self.b.call(sock_fn, &[fam, stype_ce, proto], &[Type::I32])[0];
                let fd_ok = self.b.icmp(IntCC::Sge, sfd, z32);
                self.b.brif(fd_ok, ai_got_fd, &[], ai_next, &[]);
                self.b.switch_to_block(ai_got_fd);
                let one32 = self.b.iconst(Type::I32, 1);
                let opt_slot = self.slot(4, 4)?;
                self.b.store(MemFlags::aligned(4), one32, opt_slot, 0);
                let sol_socket = self.b.iconst(Type::I32, 1);
                let so_reuseaddr = self.b.iconst(Type::I32, 2);
                let four32 = self.b.iconst(Type::I32, 4);
                let _ = self
                    .b
                    .call(setsockopt_fn, &[sfd, sol_socket, so_reuseaddr, opt_slot, four32], &[Type::I32]);
                let alen = self.b.load(Type::I32, MemFlags::aligned(4), cur, 16);
                let aptr = self.b.load(Type::Ptr, MemFlags::aligned(8), cur, 24);
                let brc = self.b.call(bind_fn, &[sfd, aptr, alen], &[Type::I32])[0];
                let b_ok = self.b.icmp(IntCC::Eq, brc, z32);
                let ai_listen = self.b.create_block();
                self.b.brif(b_ok, ai_listen, &[], ai_close_next, &[]);
                self.b.switch_to_block(ai_listen);
                let backlog = self.b.iconst(Type::I32, 128);
                let lrc = self.b.call(listen_fn, &[sfd, backlog], &[Type::I32])[0];
                let l_ok = self.b.icmp(IntCC::Eq, lrc, z32);
                let ai_win = self.b.create_block();
                self.b.brif(l_ok, ai_win, &[], ai_close_next, &[]);
                self.b.switch_to_block(ai_win);
                self.b.def_var(fd_var, sfd);
                self.b.jump(ai_done, &[]);
                self.b.switch_to_block(ai_close_next);
                let _ = self.b.call(close_fn, &[sfd], &[Type::I32]);
                self.b.jump(ai_next, &[]);
                self.b.switch_to_block(ai_next);
                let nxt = self.b.load(Type::Ptr, MemFlags::aligned(8), cur, 40);
                self.b.def_var(cur_var, nxt);
                self.b.jump(ai_hdr, &[]);
                self.b.switch_to_block(ai_done);
                let _ = self.b.call(free_gai_fn, &[head], &[]);
                let got_fd = self.b.use_var(fd_var);
                let bound = self.b.icmp(IntCC::Sge, got_fd, z32);
                let ok_bb = self.b.create_block();
                self.b.brif(bound, ok_bb, &[], fail_bb, &[]);
                self.b.switch_to_block(ok_bb);
                let tl_slot = self.slot(4, 4)?;
                self.b.store(MemFlags::aligned(4), got_fd, tl_slot, 0);
                let tl_val = self.canonical_owned(tl_slot, tl_ty)?;
                let ok_res = self.construct(ret_ty, ok_v, &[tl_val])?;
                if let Some(d) = dest {
                    self.store(d, ok_res, ret_ty)?;
                }
                self.b.jump(join_bb, &[]);
                self.b.switch_to_block(fail_bb);
                let ev = if let Some(ev) = self.emit_last_os_error(err_ty, expr)? {
                    ev
                } else {
                    let sh32 = self.b.iconst(Type::I64, 32);
                    let kind_other = self.b.iconst(Type::I64, 0);
                    let tag3 = self.b.iconst(Type::I64, 3);
                    let sh = self.b.binary(BinaryOp::Ishl, kind_other, sh32);
                    let tg = self.b.binary(BinaryOp::Bor, sh, tag3);
                    V::Scalar(self.b.cast(CastOp::Bitcast, Type::Ptr, tg))
                };
                let err_res = self.construct(ret_ty, err_v, &[ev])?;
                if let Some(d) = dest {
                    self.store(d, err_res, ret_ty)?;
                }
                self.b.jump(join_bb, &[]);
                self.b.switch_to_block(join_bb);
                self.drop_temp_arg(drop_p)?;
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }
        if name == "new"
            && values.len() == 2
            && self.world.tys.kind(values[0].1) == K::Adt
            && self.world.path_small(self.world.tys.a(values[0].1)) == "core::net::ip_addr::IpAddr"
            && values[1].1 == Ty(K::U16 as u32)
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "core::net::socket_addr::SocketAddr"
        {
            let ip_ty = values[0].1;
            let ip_adt = self.world.tys.a(ip_ty);
            let sa_adt = self.world.tys.a(ret_ty);
            if let Some(ip_v4) = self.adt_variant_by_name(ip_adt, "V4")
                && let Some(ip_v6) = self.adt_variant_by_name(ip_adt, "V6")
                && let Some(sa_v4) = self.adt_variant_by_name(sa_adt, "V4")
                && let Some(sa_v6) = self.adt_variant_by_name(sa_adt, "V6")
                && let Some(v4_def) = self.world.path_def("core::net::socket_addr::SocketAddrV4")
                && let Some(v6_def) = self.world.path_def("core::net::socket_addr::SocketAddrV6")
            {
                let v4_ty = self.world.tys.adt(v4_def, &[]);
                let v6_ty = self.world.tys.adt(v6_def, &[]);
                if let Some((v4_ip_off, v4_ip_ty)) = self.field_offset_by_name(v4_ty, "ip")?
                    && let Some((v4_port_off, _)) = self.field_offset_by_name(v4_ty, "port")?
                    && let Some((v6_ip_off, v6_ip_ty)) = self.field_offset_by_name(v6_ty, "ip")?
                    && let Some((v6_port_off, _)) = self.field_offset_by_name(v6_ty, "port")?
                    && let Some((v6_flow_off, _)) = self.field_offset_by_name(v6_ty, "flowinfo")?
                    && let Some((v6_scope_off, _)) = self.field_offset_by_name(v6_ty, "scope_id")?
                {
                    let ip_p = self.spill(values[0].0, ip_ty)?;
                    let port_v = self.scalar(values[1].0, values[1].1)?;
                    let dest = self.dest(ret_ty)?;
                    let is_v4 = self.variant_test(ip_p, ip_ty, ip_v4)?.unwrap_or_else(|| self.b.iconst(Type::I8, 1));
                    let v4_bb = self.b.create_block();
                    let v6_bb = self.b.create_block();
                    let join = self.b.create_block();
                    self.b.brif(is_v4, v4_bb, &[], v6_bb, &[]);

                    self.b.switch_to_block(v4_bb);
                    let f4 = self.project_field_any(ip_p, ip_ty, ip_v4, 0, expr)?;
                    let ipv4_val = self.read(f4, v4_ip_ty)?;
                    let v4_lay = self.lay(v4_ty)?;
                    let v4_slot = self.slot(v4_lay.size.max(1), v4_lay.align.max(1))?;
                    let v4_ip_dst = self.ptr_add(v4_slot, v4_ip_off);
                    self.store(Place::Mem(v4_ip_dst, None), ipv4_val, v4_ip_ty)?;
                    self.b.store(MemFlags::aligned(2), port_v, v4_slot, v4_port_off as i32);
                    let v4_val = self.read(Place::Mem(v4_slot, None), v4_ty)?;
                    let out4 = self.construct(ret_ty, sa_v4, &[v4_val])?;
                    if let Some(d) = dest {
                        self.store(d, out4, ret_ty)?;
                    }
                    self.b.jump(join, &[]);

                    self.b.switch_to_block(v6_bb);
                    let f6 = self.project_field_any(ip_p, ip_ty, ip_v6, 0, expr)?;
                    let ipv6_val = self.read(f6, v6_ip_ty)?;
                    let v6_lay = self.lay(v6_ty)?;
                    let v6_slot = self.slot(v6_lay.size.max(1), v6_lay.align.max(1))?;
                    let zero32 = self.b.iconst(Type::I32, 0);
                    let v6_ip_dst = self.ptr_add(v6_slot, v6_ip_off);
                    self.store(Place::Mem(v6_ip_dst, None), ipv6_val, v6_ip_ty)?;
                    self.b.store(MemFlags::aligned(2), port_v, v6_slot, v6_port_off as i32);
                    self.b.store(MemFlags::aligned(4), zero32, v6_slot, v6_flow_off as i32);
                    self.b.store(MemFlags::aligned(4), zero32, v6_slot, v6_scope_off as i32);
                    let v6_val = self.read(Place::Mem(v6_slot, None), v6_ty)?;
                    let out6 = self.construct(ret_ty, sa_v6, &[v6_val])?;
                    if let Some(d) = dest {
                        self.store(d, out6, ret_ty)?;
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
        if name == "from_raw_os_error"
            && values.len() == 1
            && values[0].1 == Tys::I32
            && self.world.tys.kind(ret_ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(ret_ty)).as_str(),
                "core::io::error::Error" | "alloc::io::error::Error" | "std::io::error::Error"
            )
        {
            let code = self.scalar(values[0].0, Tys::I32)?;
            let code64 = self.b.cast(CastOp::Zext, Type::I64, code);
            let sh32 = self.b.iconst(Type::I64, 32);
            let tag2 = self.b.iconst(Type::I64, 2);
            let shifted = self.b.binary(BinaryOp::Ishl, code64, sh32);
            let tagged = self.b.binary(BinaryOp::Bor, shifted, tag2);
            let ptr = self.b.cast(CastOp::Bitcast, Type::Ptr, tagged);
            return Ok(Some(V::Scalar(ptr)));
        }
        if name == "from_raw_fd"
            && values.len() == 1
            && values[0].1 == Tys::I32
            && self.world.tys.kind(ret_ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(ret_ty)).as_str(),
                "std::os::fd::owned::OwnedFd" | "std::fs::File"
            )
            && self.lay(ret_ty)?.size == 4
        {
            let fd = self.scalar(values[0].0, Tys::I32)?;
            let slot = self.slot(4, 4)?;
            self.b.store(MemFlags::aligned(4), fd, slot, 0);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "from"
            && values.len() == 1
            && self.world.tys.kind(values[0].1) == K::Adt
            && self.world.path_small(self.world.tys.a(values[0].1)) == "std::os::fd::owned::OwnedFd"
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "std::fs::File"
            && self.lay(values[0].1)?.size == 4
            && self.lay(ret_ty)?.size == 4
        {
            let p = self.spill(values[0].0, values[0].1)?;
            let a = self.place_addr(p, values[0].1, expr)?;
            let fd = self.b.load(Type::I32, MemFlags::aligned(4), a, 0);
            let slot = self.slot(4, 4)?;
            self.b.store(MemFlags::aligned(4), fd, slot, 0);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if matches!(name.as_str(), "add" | "sub")
            && values.len() == 2
            && self.world.tys.kind(ret_ty) == K::Adt
            && values[0].1 == ret_ty
            && values[1].1 == ret_ty
            && self.world.path_small(self.world.tys.a(ret_ty)) == "core::time::Duration"
            && let Some((secs_off, _)) = self.field_offset_by_name(ret_ty, "secs")?
            && let Some((nanos_off, _)) = self.field_offset_by_name(ret_ty, "nanos")?
        {
            let lp = self.spill(values[0].0, ret_ty)?;
            let la = self.place_addr(lp, ret_ty, expr)?;
            let rp = self.spill(values[1].0, ret_ty)?;
            let ra = self.place_addr(rp, ret_ty, expr)?;
            let ls = self.b.load(Type::I64, MemFlags::aligned(8), la, secs_off as i32);
            let rs = self.b.load(Type::I64, MemFlags::aligned(8), ra, secs_off as i32);
            let ln = self.b.load(Type::I32, MemFlags::aligned(4), la, nanos_off as i32);
            let rn = self.b.load(Type::I32, MemFlags::aligned(4), ra, nanos_off as i32);
            let bil = self.b.iconst(Type::I32, 1_000_000_000);
            let one64 = self.b.iconst(Type::I64, 1);
            let (out_s, out_n) = if name == "add" {
                let s0 = self.b.binary(BinaryOp::Iadd, ls, rs);
                let n0 = self.b.binary(BinaryOp::Iadd, ln, rn);
                let carry = self.b.icmp(IntCC::Uge, n0, bil);
                let n1 = self.b.binary(BinaryOp::Isub, n0, bil);
                let s1 = self.b.binary(BinaryOp::Iadd, s0, one64);
                (self.b.select(carry, s1, s0), self.b.select(carry, n1, n0))
            } else {
                let s0 = self.b.binary(BinaryOp::Isub, ls, rs);
                let borrow = self.b.icmp(IntCC::Ult, ln, rn);
                let n_no = self.b.binary(BinaryOp::Isub, ln, rn);
                let n_br = self.b.binary(BinaryOp::Iadd, n_no, bil);
                let s_br = self.b.binary(BinaryOp::Isub, s0, one64);
                (self.b.select(borrow, s_br, s0), self.b.select(borrow, n_br, n_no))
            };
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            self.b.store(MemFlags::aligned(8), out_s, slot, secs_off as i32);
            self.b.store(MemFlags::aligned(4), out_n, slot, nanos_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "from"
            && values.len() == 1
            && values[0].1 == Tys::U8
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "std::process::ExitCode"
        {
            let code = self.scalar(values[0].0, Tys::U8)?;
            let slot = self.slot(1, 1)?;
            self.b.store(MemFlags::aligned(1), code, slot, 0);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "mode"
            && values.len() == 2
            && self.world.tys.kind(values[0].1) == K::RefMut
            && values[1].1 == Tys::U32
            && self.world.tys.kind(self.world.tys.inner(values[0].1)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(values[0].1))) == "std::fs::OpenOptions"
            && ret_ty == values[0].1
        {
            let oo_ty = self.world.tys.inner(values[0].1);
            let (offs, ftys) = self.field_layout(oo_ty, NONE)?;
            if !ftys.is_empty()
                && let Some((mode_off, _)) = self.field_offset_by_name(ftys[0], "mode")?
            {
                let base = self.scalar(values[0].0, values[0].1)?;
                let mode_v = self.scalar(values[1].0, Tys::U32)?;
                let total_off = offs.offsets[0] + mode_off;
                self.b.store(MemFlags::aligned(4), mode_v, base, total_off as i32);
                return Ok(Some(values[0].0));
            }
        }
        if matches!(name.as_str(), "piped" | "null" | "inherit")
            && values.is_empty()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "std::process::Stdio"
        {
            let stdio_adt = self.world.tys.a(ret_ty);
            self.world.load_adt(stdio_adt);
            let (_, ftys) = self.field_layout(ret_ty, NONE)?;
            if !ftys.is_empty() && self.world.tys.kind(ftys[0]) == K::Adt {
                let inner_adt = self.world.tys.a(ftys[0]);
                let vname = match name.as_str() {
                    "piped" => "MakePipe",
                    "null" => "Null",
                    _ => "Inherit",
                };
                if let Some(var) = self.adt_variant_by_name(inner_adt, vname) {
                    let inner_v = self.construct(ftys[0], var, &[])?;
                    return self.construct(ret_ty, stdio_adt, &[inner_v]).map(Some);
                }
            }
        }
        if name == "new"
            && values.len() == 2
            && self.world.tys.kind(values[0].1) == K::U64
            && self.world.tys.kind(values[1].1) == K::U32
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "core::time::Duration"
            && let Some((secs_off, _)) = self.field_offset_by_name(ret_ty, "secs")?
            && let Some((nanos_off, _)) = self.field_offset_by_name(ret_ty, "nanos")?
        {
            let secs_in = self.scalar(values[0].0, values[0].1)?;
            let nanos_in = self.scalar(values[1].0, values[1].1)?;
            let billion32 = self.b.iconst(Type::I32, 1_000_000_000);
            let extra_secs32 = self.b.binary(BinaryOp::Udiv, nanos_in, billion32);
            let rem_nanos = self.b.binary(BinaryOp::Urem, nanos_in, billion32);
            let extra_secs = self.b.cast(CastOp::Zext, Type::I64, extra_secs32);
            let total_secs = self.b.binary(BinaryOp::Iadd, secs_in, extra_secs);
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(16), lay.align.max(8))?;
            let zero8 = self.b.iconst(Type::I8, 0);
            let sz = self.b.iconst(Type::I64, lay.size.max(16) as u128);
            self.b.memset(slot, zero8, sz);
            self.b.store(MemFlags::aligned(8), total_secs, slot, secs_off as i32);
            self.b.store(MemFlags::aligned(4), rem_nanos, slot, nanos_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if matches!(name.as_str(), "from_secs" | "from_millis" | "from_micros" | "from_nanos")
            && values.len() == 1
            && self.world.tys.kind(values[0].1) == K::U64
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "core::time::Duration"
            && let Some((secs_off, _)) = self.field_offset_by_name(ret_ty, "secs")?
            && let Some((nanos_off, _)) = self.field_offset_by_name(ret_ty, "nanos")?
        {
            let raw = self.scalar(values[0].0, values[0].1)?;
            let (secs, nanos32) = match name.as_str() {
                "from_secs" => (raw, self.b.iconst(Type::I32, 0)),
                "from_millis" => {
                    let k = self.b.iconst(Type::I64, 1000);
                    let m = self.b.iconst(Type::I64, 1_000_000);
                    let s = self.b.binary(BinaryOp::Udiv, raw, k);
                    let r = self.b.binary(BinaryOp::Urem, raw, k);
                    let n64 = self.b.binary(BinaryOp::Imul, r, m);
                    (s, self.b.cast(CastOp::Trunc, Type::I32, n64))
                }
                "from_micros" => {
                    let k = self.b.iconst(Type::I64, 1_000_000);
                    let m = self.b.iconst(Type::I64, 1000);
                    let s = self.b.binary(BinaryOp::Udiv, raw, k);
                    let r = self.b.binary(BinaryOp::Urem, raw, k);
                    let n64 = self.b.binary(BinaryOp::Imul, r, m);
                    (s, self.b.cast(CastOp::Trunc, Type::I32, n64))
                }
                _ => {
                    let k = self.b.iconst(Type::I64, 1_000_000_000);
                    let s = self.b.binary(BinaryOp::Udiv, raw, k);
                    let r = self.b.binary(BinaryOp::Urem, raw, k);
                    (s, self.b.cast(CastOp::Trunc, Type::I32, r))
                }
            };
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            self.b.store(MemFlags::aligned(8), secs, slot, secs_off as i32);
            self.b.store(MemFlags::aligned(4), nanos32, slot, nanos_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "cmp" && values.len() == 2 && self.world.tys.kind(values[0].1).is_ref() && self.world.tys.kind(values[1].1).is_ref() {
            let lt = self.world.tys.inner(values[0].1);
            if lt == self.world.tys.inner(values[1].1)
                && self.world.tys.kind(lt) == K::Adt
                && self.world.path_small(self.world.tys.a(lt)) == "core::time::Duration"
                && let Some((secs_off, _)) = self.field_offset_by_name(lt, "secs")?
                && let Some((nanos_off, _)) = self.field_offset_by_name(lt, "nanos")?
                && let Some(ord_def) = self.world.path_def("core::cmp::Ordering")
                && let (Some(less_v), Some(equal_v), Some(greater_v)) = (
                    self.adt_variant_by_name(ord_def, "Less"),
                    self.adt_variant_by_name(ord_def, "Equal"),
                    self.adt_variant_by_name(ord_def, "Greater"),
                )
            {
                let lp = self.scalar(values[0].0, values[0].1)?;
                let rp = self.scalar(values[1].0, values[1].1)?;
                let ls = self.b.load(Type::I64, MemFlags::aligned(8), lp, secs_off as i32);
                let rs = self.b.load(Type::I64, MemFlags::aligned(8), rp, secs_off as i32);
                let ln = self.b.load(Type::I32, MemFlags::aligned(4), lp, nanos_off as i32);
                let rn = self.b.load(Type::I32, MemFlags::aligned(4), rp, nanos_off as i32);
                let s_lt = self.b.icmp(IntCC::Ult, ls, rs);
                let s_gt = self.b.icmp(IntCC::Ugt, ls, rs);
                let s_eq = self.b.icmp(IntCC::Eq, ls, rs);
                let n_lt = self.b.icmp(IntCC::Ult, ln, rn);
                let n_gt = self.b.icmp(IntCC::Ugt, ln, rn);
                let eq_n_lt = self.b.binary(BinaryOp::Band, s_eq, n_lt);
                let eq_n_gt = self.b.binary(BinaryOp::Band, s_eq, n_gt);
                let is_lt = self.b.binary(BinaryOp::Bor, s_lt, eq_n_lt);
                let is_gt = self.b.binary(BinaryOp::Bor, s_gt, eq_n_gt);
                let less = self.construct(ret_ty, less_v, &[])?;
                let equal = self.construct(ret_ty, equal_v, &[])?;
                let greater = self.construct(ret_ty, greater_v, &[])?;
                let lv = self.scalar(less, ret_ty)?;
                let ev = self.scalar(equal, ret_ty)?;
                let gv = self.scalar(greater, ret_ty)?;
                let ge = self.b.select(is_gt, gv, ev);
                let out = self.b.select(is_lt, lv, ge);
                return Ok(Some(V::Scalar(out)));
            }
        }
        if name == "default"
            && values.is_empty()
            && self.world.tys.kind(ret_ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(ret_ty)).as_str(),
                "std::path::PathBuf" | "std::ffi::os_str::OsString"
            )
            && self.vec_field_offsets(ret_ty)?.is_some()
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            let zero8 = self.b.iconst(Type::I8, 0);
            let sz = self.b.iconst(Type::I64, lay.size as u128);
            self.b.memset(slot, zero8, sz);
            if let Some((ptr_off, _, _, _)) = self.vec_field_offsets(ret_ty)? {
                let dangle = self.b.iconst(Type::Ptr, 1);
                self.b.store(MemFlags::aligned(8), dangle, slot, ptr_off as i32);
            }
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if matches!(name.as_str(), "clone" | "to_owned")
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(ret_ty)).as_str(),
                "std::path::PathBuf" | "std::ffi::os_str::OsString"
            )
            && let Some((p, l, None)) = self.extract_as_bytes_arg(values[0], expr)?
            && let Some(out) = self.alloc_vec_from_slice(p, l, ret_ty, expr)?
        {
            return Ok(Some(out));
        }
        if matches!(name.as_str(), "as_ref" | "deref")
            && values.len() == 1
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.kind(ret_ty).is_ref()
            && let Some(ra) = self.rc_arc_layout(self.world.tys.inner(values[0].1))?
            && self.world.tys.inner(ret_ty) == ra.elem_ty
        {
            let addr = self.scalar(values[0].0, values[0].1)?;
            let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
            if ra.is_dyn {
                let vtable = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 8);
                let (data_ptr, _, _) = self.emit_rc_arc_dyn_data_ptr(inner_ptr, vtable);
                return Ok(Some(V::Pair(data_ptr, vtable)));
            }
            let data_ptr = self.ptr_add(inner_ptr, ra.data_off);
            if ra.slice_elem_ty.is_some() {
                let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, 8);
                return Ok(Some(V::Pair(data_ptr, len)));
            }
            return Ok(Some(V::Scalar(data_ptr)));
        }
        if name == "make_mut"
            && values.len() == 1
            && self.world.tys.kind(values[0].1) == K::RefMut
            && self.world.tys.kind(ret_ty) == K::RefMut
            && let Some(ra) = self.rc_arc_layout(self.world.tys.inner(values[0].1))?
            && ra.slice_elem_ty.is_none()
            && !ra.is_dyn
            && self.world.tys.inner(ret_ty) == ra.elem_ty
            && let Some(clone_trait) = self.world.prelude_def("Clone", true)
            && let Some(clone_def) = self.world.trait_method(clone_trait, "clone")
        {
            let rc_ty = self.world.tys.inner(values[0].1);
            let slot_ptr = self.scalar(values[0].0, values[0].1)?;
            let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), slot_ptr, 0);
            let strong_ptr = self.ptr_add(inner_ptr, ra.strong_off);
            let weak_ptr = self.ptr_add(inner_ptr, ra.weak_off);
            let strong = if ra.is_atomic {
                self.b.atomic_load(Type::I64, AtomicOrdering::Acquire, strong_ptr)
            } else {
                self.b.load(Type::I64, MemFlags::aligned(8), strong_ptr, 0)
            };
            let weak = if ra.is_atomic {
                self.b.atomic_load(Type::I64, AtomicOrdering::Acquire, weak_ptr)
            } else {
                self.b.load(Type::I64, MemFlags::aligned(8), weak_ptr, 0)
            };
            let one = self.b.iconst(Type::I64, 1);
            let s1 = self.b.icmp(IntCC::Eq, strong, one);
            let w1 = self.b.icmp(IntCC::Eq, weak, one);
            let unique = self.b.binary(BinaryOp::Band, s1, w1);
            let out_var = self.b.declare_var(Type::Ptr);
            let uniq_bb = self.b.create_block();
            let clone_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(unique, uniq_bb, &[], clone_bb, &[]);

            self.b.switch_to_block(uniq_bb);
            let cur_data = self.ptr_add(inner_ptr, ra.data_off);
            self.b.def_var(out_var, cur_data);
            self.b.jump(join, &[]);

            self.b.switch_to_block(clone_bb);
            let old_data = self.ptr_add(inner_ptr, ra.data_off);
            let cloned = self.lower_clone_value(old_data, ra.elem_ty, clone_def, expr)?;
            if !self.dead()
                && let Some(new_rc) = self.emit_rc_arc_new_sized(&ra, cloned)?
            {
                let new_ptr = self.scalar(new_rc, rc_ty)?;
                let old_slot = self.slot(8, 8)?;
                self.b.store(MemFlags::aligned(8), inner_ptr, old_slot, 0);
                self.b.store(MemFlags::aligned(8), new_ptr, slot_ptr, 0);
                let pad = self.cleanup_pad()?;
                self.drop_glue(old_slot, rc_ty, pad)?;
                if !self.dead() {
                    let new_data = self.ptr_add(new_ptr, ra.data_off);
                    self.b.def_var(out_var, new_data);
                    self.b.jump(join, &[]);
                }
            }
            self.b.switch_to_block(join);
            return Ok(Some(V::Scalar(self.b.use_var(out_var))));
        }
        if name == "as_ptr"
            && values.len() == 1
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.kind(ret_ty).is_ptr()
            && let Some(ra) = self.rc_arc_layout(self.world.tys.inner(values[0].1))?
        {
            let addr = self.scalar(values[0].0, values[0].1)?;
            let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
            if ra.is_dyn {
                let vtable = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 8);
                let (data_ptr, _, _) = self.emit_rc_arc_dyn_data_ptr(inner_ptr, vtable);
                return Ok(Some(V::Pair(data_ptr, vtable)));
            }
            let data_ptr = self.ptr_add(inner_ptr, ra.data_off);
            if ra.slice_elem_ty.is_some() {
                let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, 8);
                return Ok(Some(V::Pair(data_ptr, len)));
            }
            return Ok(Some(V::Scalar(data_ptr)));
        }
        if name == "ptr_eq"
            && values.len() == 2
            && ret_ty == Tys::BOOL
            && self.world.tys.kind(values[0].1).is_ref()
            && self.world.tys.kind(values[1].1).is_ref()
            && let handle = self.world.tys.inner(values[0].1)
            && handle == self.world.tys.inner(values[1].1)
            && (self.rc_arc_layout(handle)?.is_some() || self.weak_rc_arc_layout(handle)?.is_some())
        {
            let a_addr = self.scalar(values[0].0, values[0].1)?;
            let b_addr = self.scalar(values[1].0, values[1].1)?;
            let ap = self.b.load(Type::Ptr, MemFlags::aligned(8), a_addr, 0);
            let bp = self.b.load(Type::Ptr, MemFlags::aligned(8), b_addr, 0);
            return Ok(Some(V::Scalar(self.b.icmp(IntCC::Eq, ap, bp))));
        }
        if name == "try_unwrap"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
            && let Some(ra) = self.rc_arc_layout(values[0].1)?
            && ra.slice_elem_ty.is_none()
            && !ra.is_dyn
        {
            let res_def = self.world.tys.a(ret_ty);
            if let (Some(ok_v), Some(err_v)) = (self.adt_variant_by_name(res_def, "Ok"), self.adt_variant_by_name(res_def, "Err")) {
                let inner_ptr = self.scalar(values[0].0, values[0].1)?;
                let strong_ptr = self.ptr_add(inner_ptr, ra.strong_off);
                let weak_ptr = self.ptr_add(inner_ptr, ra.weak_off);
                let one64 = self.b.iconst(Type::I64, 1);
                let zero64 = self.b.iconst(Type::I64, 0);
                let is_unique = if ra.is_atomic {
                    let (_, matched) = self
                        .b
                        .atomic_cas(AtomicOrdering::Acquire, AtomicOrdering::Relaxed, strong_ptr, one64, zero64);
                    matched
                } else {
                    let cur = self.b.load(Type::I64, MemFlags::aligned(8), strong_ptr, 0);
                    self.b.icmp(IntCC::Eq, cur, one64)
                };
                let dest = self.dest(ret_ty)?;
                let ok_bb = self.b.create_block();
                let free_bb = self.b.create_block();
                let err_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(is_unique, ok_bb, &[], err_bb, &[]);
                self.b.switch_to_block(ok_bb);
                if !ra.is_atomic {
                    self.b.store(MemFlags::aligned(8), zero64, strong_ptr, 0);
                }
                let data_ptr = self.ptr_add(inner_ptr, ra.data_off);
                let moved = self.read(Place::Mem(data_ptr, None), ra.elem_ty)?;
                let ov = self.construct(ret_ty, ok_v, &[moved])?;
                if let Some(d) = dest {
                    self.store(d, ov, ret_ty)?;
                }
                let old_weak = if ra.is_atomic {
                    self.b.atomic_rmw(RmwOp::Sub, AtomicOrdering::AcqRel, weak_ptr, one64)
                } else {
                    let cur = self.b.load(Type::I64, MemFlags::aligned(8), weak_ptr, 0);
                    let dec = self.b.binary(BinaryOp::Isub, cur, one64);
                    self.b.store(MemFlags::aligned(8), dec, weak_ptr, 0);
                    cur
                };
                let last_weak = self.b.icmp(IntCC::Eq, old_weak, one64);
                self.b.brif(last_weak, free_bb, &[], join, &[]);
                self.b.switch_to_block(free_bb);
                if ra.fixed_size > 0
                    && !ra.is_system
                    && let Some(dealloc_fn) = self.alloc_import("__rust_dealloc")
                {
                    let sz = self.b.iconst(Type::I64, ra.fixed_size as u128);
                    let al = self.b.iconst(Type::I64, ra.inner_align.max(1) as u128);
                    self.b.call(dealloc_fn, &[inner_ptr, sz, al], &[]);
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(err_bb);
                let ev = self.construct(ret_ty, err_v, &[V::Scalar(inner_ptr)])?;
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
        if name == "increment_strong_count"
            && values.len() == 1
            && ret_ty == Tys::UNIT
            && self.world.tys.kind(values[0].1).is_ptr()
            && self.world.path_small(def).contains("::arc::")
        {
            let pointee = self.world.tys.inner(values[0].1);
            let p_lay = self.lay(values[0].1)?;
            let one64 = self.b.iconst(Type::I64, 1);
            if matches!(p_lay.repr, Repr::Scalar(_)) {
                let data_ptr = self.scalar(values[0].0, values[0].1)?;
                let play = self.lay(pointee)?;
                let ea = u64::from(play.align.max(1));
                let data_off = (16 + ea - 1) & !(ea - 1);
                let off_p = self.b.iconst(Type::Ptr, data_off as u128);
                let inner_ptr = self.b.binary(BinaryOp::Isub, data_ptr, off_p);
                let _ = self.b.atomic_rmw(RmwOp::Add, AtomicOrdering::Relaxed, inner_ptr, one64);
                return Ok(Some(V::Zst));
            } else if matches!(p_lay.repr, Repr::Pair(_, _)) && self.world.tys.kind(pointee) == K::Dyn {
                let (data_ptr, vtable) = self.pair(values[0].0, values[0].1)?;
                let align = self.b.load(Type::I64, MemFlags::aligned(8), vtable, 16);
                let am1 = self.b.binary(BinaryOp::Isub, align, one64);
                let sixteen = self.b.iconst(Type::I64, 16);
                let sum = self.b.binary(BinaryOp::Iadd, sixteen, am1);
                let neg1 = self.b.iconst(Type::I64, u64::MAX as u128);
                let mask = self.b.binary(BinaryOp::Bxor, am1, neg1);
                let data_off = self.b.binary(BinaryOp::Band, sum, mask);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, data_off);
                let inner_ptr = self.b.binary(BinaryOp::Isub, data_ptr, off_p);
                let _ = self.b.atomic_rmw(RmwOp::Add, AtomicOrdering::Relaxed, inner_ptr, one64);
                return Ok(Some(V::Zst));
            }
        }
        if name == "get_mut"
            && values.len() == 1
            && self.world.tys.kind(values[0].1) == K::RefMut
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
            && let Some(ra) = self.rc_arc_layout(self.world.tys.inner(values[0].1))?
            && !ra.is_dyn
        {
            let opt_def = self.world.tys.a(ret_ty);
            if let (Some(some_v), Some(none_v)) = (self.adt_variant_by_name(opt_def, "Some"), self.adt_variant_by_name(opt_def, "None")) {
                let addr = self.scalar(values[0].0, values[0].1)?;
                let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
                let strong_ptr = self.ptr_add(inner_ptr, ra.strong_off);
                let weak_ptr = self.ptr_add(inner_ptr, ra.weak_off);
                let one64 = self.b.iconst(Type::I64, 1);
                let sc = if ra.is_atomic {
                    self.b.atomic_load(Type::I64, AtomicOrdering::Acquire, strong_ptr)
                } else {
                    self.b.load(Type::I64, MemFlags::aligned(8), strong_ptr, 0)
                };
                let wc = if ra.is_atomic {
                    self.b.atomic_load(Type::I64, AtomicOrdering::Acquire, weak_ptr)
                } else {
                    self.b.load(Type::I64, MemFlags::aligned(8), weak_ptr, 0)
                };
                let s1 = self.b.icmp(IntCC::Eq, sc, one64);
                let w1 = self.b.icmp(IntCC::Eq, wc, one64);
                let uniq = self.b.binary(BinaryOp::Band, s1, w1);
                let dest = self.dest(ret_ty)?;
                let some_bb = self.b.create_block();
                let none_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(uniq, some_bb, &[], none_bb, &[]);
                self.b.switch_to_block(some_bb);
                let data_ptr = self.ptr_add(inner_ptr, ra.data_off);
                let payload = if ra.slice_elem_ty.is_some() {
                    let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, 8);
                    V::Pair(data_ptr, len)
                } else {
                    V::Scalar(data_ptr)
                };
                let sv = self.construct(ret_ty, some_v, &[payload])?;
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
        if name == "scope"
            && values.len() == 1
            && self.world.path_small(def) == "std::thread::scoped::scope"
            && let Some(v) = self.try_lower_thread_scope(values[0], ret_ty, expr)?
        {
            return Ok(Some(v));
        }
        if name == "spawn"
            && values.len() == 1
            && matches!(
                self.world.path_small(def).as_str(),
                "std::thread::spawn" | "std::thread::functions::spawn"
            )
            && let Some(v) = self.try_lower_thread_free_spawn(values[0], ret_ty, expr)?
        {
            return Ok(Some(v));
        }
        if name == "new"
            && values.is_empty()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "std::thread::builder::Builder"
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
            && self.world.path_small(self.world.tys.a(ret_ty)) == "std::sync::poison::condvar::Condvar"
        {
            return self.lower_zero_value(ret_ty).map(Some);
        }
        if name == "new"
            && values.is_empty()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "std::ffi::os_str::OsString"
            && let Some((in1_off, buf_ty)) = self.field_offset_by_name(ret_ty, "inner")?
            && let Some((in2_off, vec_ty)) = self.field_offset_by_name(buf_ty, "inner")?
            && let Some((ptr_off, cap_off, len_off, _)) = self.vec_field_offsets(vec_ty)?
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            let vbase = self.ptr_add(slot, in1_off + in2_off);
            let dangling = self.b.iconst(Type::Ptr, 1);
            let zero64 = self.b.iconst(Type::I64, 0);
            self.b.store(MemFlags::aligned(8), dangling, vbase, ptr_off as i32);
            self.b.store(MemFlags::aligned(8), zero64, vbase, cap_off as i32);
            self.b.store(MemFlags::aligned(8), zero64, vbase, len_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "from_vec"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "std::ffi::os_str::OsString"
            && let Some((in1_off, buf_ty)) = self.field_offset_by_name(ret_ty, "inner")?
            && let Some((in2_off, vec_ty)) = self.field_offset_by_name(buf_ty, "inner")?
            && let Some((dst_ptr_off, dst_cap_off, dst_len_off, dst_elem)) = self.vec_field_offsets(vec_ty)?
            && dst_elem == Tys::U8
            && let Some((src_ptr_off, src_cap_off, src_len_off, src_elem)) = self.vec_field_offsets(values[0].1)?
            && src_elem == Tys::U8
        {
            let src_p = self.spill(values[0].0, values[0].1)?;
            let src_addr = self.place_addr(src_p, values[0].1, expr)?;
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), src_addr, src_ptr_off as i32);
            let cap = self.b.load(Type::I64, MemFlags::aligned(8), src_addr, src_cap_off as i32);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), src_addr, src_len_off as i32);
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            let vbase = self.ptr_add(slot, in1_off + in2_off);
            self.b.store(MemFlags::aligned(8), ptr, vbase, dst_ptr_off as i32);
            self.b.store(MemFlags::aligned(8), cap, vbase, dst_cap_off as i32);
            self.b.store(MemFlags::aligned(8), len, vbase, dst_len_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "new"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "core::sync::atomic::Atomic"
            && let Some(elem_ty) = self.world.tys.args_of(ret_ty).first().copied()
            && values[0].1 == elem_ty
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            self.store(Place::Mem(slot, None), values[0].0, elem_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if matches!(name.as_str(), "new" | "default")
            && values.is_empty()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "std::sync::once_lock::OnceLock"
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
        if name == "from"
            && values.len() == 1
            && let Some(v) = self.try_lower_once_lock_from(values[0], ret_ty)?
        {
            return Ok(Some(v));
        }
        if let Some(v) = self.try_lower_std_fs_path_env_call(def, &name, values, ret_ty, expr)? {
            return Ok(Some(v));
        }
        if name == "var_os"
            && values.len() == 1
            && self.world.path_small(def) == "std::env::var_os"
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty).len() == 1
            && let Some(v) = self.try_lower_env_var_os(values[0], ret_ty, expr)?
        {
            return Ok(Some(v));
        }
        if let Some(hm) = self.hash_map_layout(ret_ty)?.or(self.hash_set_layout(ret_ty)?) {
            if name == "with_capacity_and_hasher" && values.len() == 2 && values[0].1 == Tys::USIZE && values[1].1 == hm.s_ty {
                let cap = self.scalar(values[0].0, Tys::USIZE)?;
                return self.emit_hashmap_init(&hm, ret_ty, Some(cap), values[1].0);
            }
            if name == "with_hasher" && values.len() == 1 && values[0].1 == hm.s_ty {
                return self.emit_hashmap_init(&hm, ret_ty, None, values[0].0);
            }
            if matches!(name.as_str(), "new" | "default")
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

    fn try_lower_once_lock_from(&mut self, value: (V, Ty), ret_ty: Ty) -> R<Option<V>> {
        if self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "std::sync::once_lock::OnceLock"
            && self.world.tys.args_of(ret_ty).first().copied() == Some(value.1)
            && let Some((once_off, once_ty)) = self.field_offset_by_name(ret_ty, "once")?
            && let Some((once_in_rel, once_in_ty)) = self.field_offset_by_name(once_ty, "inner")?
            && let Some((sq_rel, _)) = self.field_offset_by_name(once_in_ty, "state_and_queued")?
            && let Some((val_off, _)) = self.field_offset_by_name(ret_ty, "value")?
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            let zero32 = self.b.iconst(Type::I32, 0);
            self.b
                .store(MemFlags::aligned(4), zero32, slot, (once_off + once_in_rel + sq_rel) as i32);
            let vp = self.ptr_add(slot, val_off);
            self.store(Place::Mem(vp, None), value.0, value.1)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        Ok(None)
    }

    pub(super) fn try_lower_sync_map_str_cmp_method(&mut self, def: u32, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if values.is_empty() {
            return Ok(None);
        }
        let name = self.world.name(def).to_string();
        let recv_ty = values[0].1;
        let rk = self.world.tys.kind(recv_ty);

        if name == "into" && values.len() == 1 && self.is_owned_fd_type(recv_ty) && self.is_owned_fd_type(ret_ty) {
            return self.try_lower_sync_or_map_call(def, values, ret_ty, expr);
        }

        if name == "assume_init"
            && values.len() == 1
            && let Some(ra) = self.rc_arc_layout(recv_ty)?
            && ra.is_atomic
            && self.world.tys.kind(ra.elem_ty) == K::Adt
            && self
                .world
                .path_eq(self.world.tys.a(ra.elem_ty), "core::mem::maybe_uninit::MaybeUninit")
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.tys.a(ret_ty) == self.world.tys.a(recv_ty)
            && let [elem, alloc @ ..] = self.world.tys.args_of(ret_ty)
            && self.world.tys.args_of(ra.elem_ty) == [*elem]
            && self.world.tys.args_of(recv_ty).get(1..) == Some(alloc)
        {
            return Ok(Some(values[0].0));
        }
        if name == "into"
            && values.len() == 1
            && let Some(v) = self.try_lower_once_lock_from(values[0], ret_ty)?
        {
            return Ok(Some(v));
        }
        if name == "display"
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "std::path::Display"
            && let Some((p, l, None)) = self.extract_as_bytes_arg(values[0], expr)?
        {
            let slot = self.slot(16, 8)?;
            self.b.store(MemFlags::aligned(8), p, slot, 0);
            self.b.store(MemFlags::aligned(8), l, slot, 8);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }

        if name == "as_ptr"
            && values.len() == 1
            && rk == K::Ref
            && self.world.tys.kind(ret_ty) == K::Ptr
            && let Some(ra) = self.weak_rc_arc_layout(self.world.tys.inner(recv_ty))?
            && self.world.tys.inner(ret_ty) == ra.elem_ty
        {
            let addr = self.scalar(values[0].0, recv_ty)?;
            let inner = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
            let sentinel = self.b.iconst(Type::Ptr, u64::MAX as u128);
            let empty = self.b.icmp(IntCC::Eq, inner, sentinel);
            let (data, meta) = if ra.is_dyn {
                let vtable = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 8);
                (self.emit_rc_arc_dyn_data_ptr(inner, vtable).0, Some(vtable))
            } else {
                let len = ra.slice_elem_ty.map(|_| self.b.load(Type::I64, MemFlags::aligned(8), addr, 8));
                (self.ptr_add(inner, ra.data_off), len)
            };
            let ptr = self.b.select(empty, inner, data);
            return Ok(Some(match meta {
                Some(m) => V::Pair(ptr, m),
                None => V::Scalar(ptr),
            }));
        }
        if matches!(name.as_str(), "as_ref" | "deref")
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.kind(ret_ty).is_ref()
            && let Some(ra) = self.rc_arc_layout(self.world.tys.inner(recv_ty))?
            && self.world.tys.inner(ret_ty) == ra.elem_ty
        {
            let self_ptr = self.scalar(values[0].0, recv_ty)?;
            let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), self_ptr, 0);
            if ra.is_dyn {
                let vtable = self.b.load(Type::Ptr, MemFlags::aligned(8), self_ptr, 8);
                let (val_ptr, _, _) = self.emit_rc_arc_dyn_data_ptr(inner_ptr, vtable);
                return Ok(Some(V::Pair(val_ptr, vtable)));
            }
            let val_ptr = self.ptr_add(inner_ptr, ra.data_off);
            if ra.slice_elem_ty.is_some() {
                let len = self.b.load(Type::I64, MemFlags::aligned(8), self_ptr, 8);
                return Ok(Some(V::Pair(val_ptr, len)));
            }
            return Ok(Some(V::Scalar(val_ptr)));
        }

        if name == "mode"
            && values.len() == 2
            && rk == K::RefMut
            && values[1].1 == Tys::U32
            && ret_ty == recv_ty
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
        {
            let inner_ty = self.world.tys.inner(recv_ty);
            let ip = self.world.path_small(self.world.tys.a(inner_ty));
            if ip == "std::fs::OpenOptions" {
                let (offs, ftys) = self.field_layout(inner_ty, NONE)?;
                if !ftys.is_empty()
                    && let Some((mode_off, _)) = self.field_offset_by_name(ftys[0], "mode")?
                {
                    let base = self.scalar(values[0].0, recv_ty)?;
                    let mode_v = self.scalar(values[1].0, Tys::U32)?;
                    self.b
                        .store(MemFlags::aligned(4), mode_v, base, (offs.offsets[0] + mode_off) as i32);
                    return Ok(Some(values[0].0));
                }
            }
            if ip == "std::fs::DirBuilder"
                && let Some((in_off, in_ty)) = self.field_offset_by_name(inner_ty, "inner")?
                && let Some((mode_off, _)) = self.field_offset_by_name(in_ty, "mode")?
            {
                let base = self.scalar(values[0].0, recv_ty)?;
                let mode_v = self.scalar(values[1].0, Tys::U32)?;
                self.b.store(MemFlags::aligned(4), mode_v, base, (in_off + mode_off) as i32);
                return Ok(Some(values[0].0));
            }
        }
        if matches!(name.as_str(), "alloc" | "alloc_zeroed" | "dealloc" | "realloc")
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "std::alloc::System"
        {
            match name.as_str() {
                "alloc" | "alloc_zeroed" if values.len() == 2 => {
                    let sym = if name == "alloc" { "__rust_alloc" } else { "__rust_alloc_zeroed" };
                    if let Some(afn) = self.alloc_import(sym) {
                        let lp = self.spill(values[1].0, values[1].1)?;
                        let la = self.place_addr(lp, values[1].1, expr)?;
                        let sz = self.b.load(Type::I64, MemFlags::aligned(8), la, 0);
                        let al = self.b.load(Type::I64, MemFlags::aligned(8), la, 8);
                        let ptr = self.b.call(afn, &[sz, al], &[Type::Ptr])[0];
                        return Ok(Some(V::Scalar(ptr)));
                    }
                }
                "dealloc" if values.len() == 3 && ret_ty == Tys::UNIT => {
                    if let Some(dfn) = self.alloc_import("__rust_dealloc") {
                        let ptr = self.scalar(values[1].0, values[1].1)?;
                        let lp = self.spill(values[2].0, values[2].1)?;
                        let la = self.place_addr(lp, values[2].1, expr)?;
                        let sz = self.b.load(Type::I64, MemFlags::aligned(8), la, 0);
                        let al = self.b.load(Type::I64, MemFlags::aligned(8), la, 8);
                        self.b.call(dfn, &[ptr, sz, al], &[]);
                        return Ok(Some(V::Zst));
                    }
                }
                "realloc" if values.len() == 4 => {
                    if let Some(rfn) = self.alloc_import("__rust_realloc") {
                        let ptr = self.scalar(values[1].0, values[1].1)?;
                        let lp = self.spill(values[2].0, values[2].1)?;
                        let la = self.place_addr(lp, values[2].1, expr)?;
                        let old_sz = self.b.load(Type::I64, MemFlags::aligned(8), la, 0);
                        let al = self.b.load(Type::I64, MemFlags::aligned(8), la, 8);
                        let new_sz = self.scalar(values[3].0, Tys::USIZE)?;
                        let nptr = self.b.call(rfn, &[ptr, old_sz, al, new_sz], &[Type::Ptr])[0];
                        return Ok(Some(V::Scalar(nptr)));
                    }
                }
                _ => {}
            }
        }
        if matches!(name.as_str(), "get_ref" | "get_mut")
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))).as_str(),
                "alloc::io::buffered::bufreader::BufReader" | "alloc::io::buffered::bufwriter::BufWriter"
            )
            && self.world.tys.kind(ret_ty).is_ref()
            && let Some((inner_off, _)) = self.field_offset_by_name(self.world.tys.inner(recv_ty), "inner")?
        {
            let base = self.scalar(values[0].0, recv_ty)?;
            let ip = self.ptr_add(base, inner_off);
            return Ok(Some(V::Scalar(ip)));
        }
        if name == "as_os_str"
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "std::path::PathBuf"
            && let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(self.world.tys.inner(recv_ty))?
        {
            let base = self.scalar(values[0].0, recv_ty)?;
            let p = self.b.load(Type::Ptr, MemFlags::aligned(8), base, ptr_off as i32);
            let l = self.b.load(Type::I64, MemFlags::aligned(8), base, len_off as i32);
            return Ok(Some(V::Pair(p, l)));
        }
        if name == "clone"
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.tys.inner(recv_ty) == ret_ty
            && matches!(
                self.world.path_small(self.world.tys.a(ret_ty)).as_str(),
                "std::hash::random::RandomState"
                    | "std::collections::hash::map::RandomState"
                    | "std::hash::random::DefaultHasher"
                    | "core::net::socket_addr::SocketAddr"
            )
        {
            let src = self.scalar(values[0].0, recv_ty)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            if lay.size > 0 {
                let sz = self.b.iconst(Type::I64, lay.size as u128);
                self.b.memcpy(slot, src, sz);
            }
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "build_hasher"
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))).as_str(),
                "std::hash::random::RandomState" | "std::collections::hash::map::RandomState"
            )
            && self.is_default_hasher(ret_ty)
        {
            let rs_ptr = self.scalar(values[0].0, recv_ty)?;
            if let Some((slot, ty)) = self.emit_build_hasher(rs_ptr, self.world.tys.inner(recv_ty), expr)?
                && ty == ret_ty
            {
                return self.canonical_owned(slot, ret_ty).map(Some);
            }
        }
        if name == "write"
            && values.len() == 2
            && rk == K::RefMut
            && ret_ty == Tys::UNIT
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "std::hash::random::DefaultHasher"
            && self.world.tys.kind(values[1].1).is_ref()
            && self.world.tys.kind(self.world.tys.inner(values[1].1)) == K::Slice
            && self.world.tys.inner(self.world.tys.inner(values[1].1)) == Tys::U8
        {
            let h_addr = self.scalar(values[0].0, recv_ty)?;
            let (bp, bl) = self.pair(values[1].0, values[1].1)?;
            if self.emit_hasher_write_bytes(h_addr, self.world.tys.inner(recv_ty), bp, bl, expr)? {
                return Ok(Some(V::Zst));
            }
        }
        if name == "finish"
            && values.len() == 1
            && rk.is_ref()
            && ret_ty == Ty(K::U64 as u32)
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "std::hash::random::DefaultHasher"
        {
            let h_addr = self.scalar(values[0].0, recv_ty)?;
            return Ok(Some(V::Scalar(self.finish_random_hasher(h_addr))));
        }
        if matches!(
            name.as_str(),
            "write_u8"
                | "write_i8"
                | "write_u16"
                | "write_i16"
                | "write_u32"
                | "write_i32"
                | "write_u64"
                | "write_i64"
                | "write_u128"
                | "write_i128"
                | "write_usize"
                | "write_isize"
        ) && values.len() == 2
            && rk == K::RefMut
            && ret_ty == Tys::UNIT
            && self.world.tys.kind(values[1].1).is_int()
        {
            let h_ty = self.world.tys.inner(recv_ty);
            let h_addr = self.scalar(values[0].0, recv_ty)?;
            if self.is_default_hasher(h_ty) {
                if self.emit_hasher_write_int(h_addr, h_ty, values[1].0, values[1].1, expr)? {
                    return Ok(Some(V::Zst));
                }
            } else if let Some(hasher_trait) = self.world.path_def("core::hash::Hasher")
                && let Some(this_m) = self.world.trait_method(hasher_trait, &name)
                && let Some((m_fn, m_list)) = self.world.resolve_trait_call(this_m, &[h_ty])
                && self.world.ext.def_src.contains_key(&m_fn)
                && let Some(write_m) = self.world.trait_method(hasher_trait, "write")
                && let Some((impl_fn, rlist)) = self.world.resolve_trait_call(write_m, &[h_ty])
            {
                let m_args = self.world.tys.tuple(&m_list);
                let rargs = self.world.tys.tuple(&rlist);
                if self.world.ext_mono(m_fn, m_args).is_none()
                    && (!self.world.ext.def_src.contains_key(&impl_fn) || self.world.ext_mono(impl_fn, rargs).is_some())
                {
                    let ilay = self.lay(values[1].1)?;
                    let tmp = self.slot(ilay.size.max(1), ilay.align.max(1))?;
                    self.store(Place::Mem(tmp, None), values[1].0, values[1].1)?;
                    let len = self.b.iconst(Type::I64, ilay.size as u128);
                    let sl = self.world.tys.slice(Tys::U8);
                    let sl_ref = self.world.tys.reference(sl, false);
                    let abi = self.abi_for(impl_fn, rargs, expr)?;
                    let _ = self.call_args(&abi, &[values[0], (V::Pair(tmp, len), sl_ref)], Tys::UNIT)?;
                    return Ok(Some(V::Zst));
                }
            }
        }
        if name == "hash" && values.len() == 2 && rk.is_ref() && self.world.tys.kind(values[1].1) == K::RefMut && ret_ty == Tys::UNIT {
            let val_ty = self.world.tys.inner(recv_ty);
            let vk = self.world.tys.kind(val_ty);
            let h_ty = self.world.tys.inner(values[1].1);
            if self.is_default_hasher(h_ty)
                && (vk.is_int()
                    || matches!(vk, K::Bool | K::Char)
                    || (vk == K::Adt && self.world.path_eq(self.world.tys.a(val_ty), "std::thread::id::ThreadId")))
            {
                let h_addr = self.scalar(values[1].0, values[1].1)?;
                if self.emit_hash_value(values[0].0, recv_ty, h_addr, h_ty, expr)? {
                    return Ok(Some(V::Zst));
                }
            }
        }
        if matches!(name.as_str(), "eq" | "ne")
            && values.len() == 2
            && rk.is_ref()
            && self.world.tys.kind(values[1].1).is_ref()
            && ret_ty == Tys::BOOL
            && self.world.tys.inner(recv_ty) == self.world.tys.inner(values[1].1)
        {
            let mut l_ty_u = recv_ty;
            let mut r_ty_u = values[1].1;
            let mut l_val_u = values[0].0;
            let mut r_val_u = values[1].0;
            while self.world.tys.kind(l_ty_u).is_ref() && self.world.tys.kind(self.world.tys.inner(l_ty_u)).is_ref() {
                let lp = self.scalar(l_val_u, l_ty_u)?;
                l_ty_u = self.world.tys.inner(l_ty_u);
                l_val_u = self.read(Place::Mem(lp, None), l_ty_u)?;
            }
            while self.world.tys.kind(r_ty_u).is_ref() && self.world.tys.kind(self.world.tys.inner(r_ty_u)).is_ref() {
                let rp = self.scalar(r_val_u, r_ty_u)?;
                r_ty_u = self.world.tys.inner(r_ty_u);
                r_val_u = self.read(Place::Mem(rp, None), r_ty_u)?;
            }
            let inner_ty = self.world.tys.inner(l_ty_u);
            if inner_ty == self.world.tys.inner(r_ty_u)
                && self.world.tys.kind(inner_ty) == K::Adt
                && self.world.path_small(self.world.tys.a(inner_ty)) == "std::env::VarError"
            {
                let adt = self.world.tys.a(inner_ty);
                if let Some(np_v) = self.adt_variant_by_name(adt, "NotPresent")
                    && let Some(nu_v) = self.adt_variant_by_name(adt, "NotUnicode")
                {
                    let lp = Place::Mem(self.scalar(l_val_u, l_ty_u)?, None);
                    let rp = Place::Mem(self.scalar(r_val_u, r_ty_u)?, None);
                    let l_np = self.variant_test(lp, inner_ty, np_v)?.unwrap_or_else(|| self.b.iconst(Type::I8, 0));
                    let r_np = self.variant_test(rp, inner_ty, np_v)?.unwrap_or_else(|| self.b.iconst(Type::I8, 0));
                    let same_tag = self.b.icmp(IntCC::Eq, l_np, r_np);
                    let res_var = self.b.declare_var(Type::I8);
                    let zero8 = self.b.iconst(Type::I8, 0);
                    let one8 = self.b.iconst(Type::I8, 1);
                    self.b.def_var(res_var, zero8);
                    let same_bb = self.b.create_block();
                    let np_bb = self.b.create_block();
                    let nu_bb = self.b.create_block();
                    let done_bb = self.b.create_block();
                    self.b.brif(same_tag, same_bb, &[], done_bb, &[]);
                    self.b.switch_to_block(same_bb);
                    self.b.brif(l_np, np_bb, &[], nu_bb, &[]);
                    self.b.switch_to_block(np_bb);
                    self.b.def_var(res_var, one8);
                    self.b.jump(done_bb, &[]);
                    self.b.switch_to_block(nu_bb);
                    let lf = self.project_field_any(lp, inner_ty, nu_v, 0, expr)?;
                    let rf = self.project_field_any(rp, inner_ty, nu_v, 0, expr)?;
                    if let Some(os_def) = self.world.path_def("std::ffi::os_str::OsString") {
                        let os_ty = self.world.tys.adt(os_def, &[]);
                        if let Some((po, _, lo, _)) = self.vec_field_offsets(os_ty)? {
                            let la = self.place_addr(lf, os_ty, expr)?;
                            let ra = self.place_addr(rf, os_ty, expr)?;
                            let lp0 = self.b.load(Type::Ptr, MemFlags::aligned(8), la, po as i32);
                            let ll0 = self.b.load(Type::I64, MemFlags::aligned(8), la, lo as i32);
                            let rp0 = self.b.load(Type::Ptr, MemFlags::aligned(8), ra, po as i32);
                            let rl0 = self.b.load(Type::I64, MemFlags::aligned(8), ra, lo as i32);
                            let eq_b = self.emit_memcmp_eq(lp0, ll0, rp0, rl0, 1, false);
                            self.b.def_var(res_var, eq_b);
                        }
                    }
                    self.b.jump(done_bb, &[]);
                    self.b.switch_to_block(done_bb);
                    let eq_v = self.b.use_var(res_var);
                    let out = if name == "ne" {
                        self.b.binary(BinaryOp::Bxor, eq_v, one8)
                    } else {
                        eq_v
                    };
                    return Ok(Some(V::Scalar(out)));
                }
            }
            if let Some(ral) = self.rc_arc_layout(inner_ty)?
                && (ral.elem_ty == Tys::STR
                    || (self.world.tys.kind(ral.elem_ty) == K::Slice && self.world.tys.inner(ral.elem_ty) == Tys::U8))
            {
                let la = self.scalar(values[0].0, recv_ty)?;
                let ra = self.scalar(values[1].0, values[1].1)?;
                let lbox = self.b.load(Type::Ptr, MemFlags::aligned(8), la, 0);
                let llen = self.b.load(Type::I64, MemFlags::aligned(8), la, 8);
                let rbox = self.b.load(Type::Ptr, MemFlags::aligned(8), ra, 0);
                let rlen = self.b.load(Type::I64, MemFlags::aligned(8), ra, 8);
                let ldata = self.ptr_add(lbox, ral.data_off);
                let rdata = self.ptr_add(rbox, ral.data_off);
                let out = self.emit_memcmp_eq(ldata, llen, rdata, rlen, 1, name == "ne");
                return Ok(Some(V::Scalar(out)));
            }
        }
        if matches!(name.as_str(), "read" | "write" | "append" | "create" | "create_new" | "truncate")
            && values.len() == 2
            && rk == K::RefMut
            && values[1].1 == Tys::BOOL
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "std::fs::OpenOptions"
        {
            let oo_ty = self.world.tys.inner(recv_ty);
            let oo_adt = self.world.tys.a(oo_ty);
            self.world.load_adt(oo_adt);
            let (oo_flay, oo_ftys) = self.field_layout(oo_ty, NONE)?;
            if !oo_ftys.is_empty()
                && let Some((f_rel, _)) = self.field_offset_by_name(oo_ftys[0], &name)?
            {
                let self_p = self.scalar(values[0].0, recv_ty)?;
                let bv = self.scalar(values[1].0, Tys::BOOL)?;
                self.b.store(MemFlags::aligned(1), bv, self_p, (oo_flay.offsets[0] + f_rel) as i32);
                return Ok(Some(V::Scalar(self_p)));
            }
        }
        if name == "custom_flags"
            && values.len() == 2
            && rk == K::RefMut
            && values[1].1 == Tys::I32
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "std::fs::OpenOptions"
        {
            let oo_ty = self.world.tys.inner(recv_ty);
            let oo_adt = self.world.tys.a(oo_ty);
            self.world.load_adt(oo_adt);
            let (oo_flay, oo_ftys) = self.field_layout(oo_ty, NONE)?;
            if !oo_ftys.is_empty()
                && let Some((f_rel, _)) = self.field_offset_by_name(oo_ftys[0], "custom_flags")?
            {
                let self_p = self.scalar(values[0].0, recv_ty)?;
                let iv = self.scalar(values[1].0, Tys::I32)?;
                self.b.store(MemFlags::aligned(4), iv, self_p, (oo_flay.offsets[0] + f_rel) as i32);
                return Ok(Some(V::Scalar(self_p)));
            }
        }
        if name == "exists"
            && values.len() == 1
            && rk.is_ref()
            && ret_ty == Tys::BOOL
            && let Some((p, l, None)) = self.extract_as_bytes_arg(values[0], expr)?
            && let Some((alloc_fn, dealloc_fn)) = self.alloc_import("__rust_alloc").zip(self.alloc_import("__rust_dealloc"))
        {
            let access_fn = self.ctx.get_or_declare_func(
                self.module,
                "access",
                Signature::new(&[Type::Ptr, Type::I32], &[Type::I32]),
                Linkage::Import,
                Visibility::Default,
            );
            let zero8 = self.b.iconst(Type::I8, 0);
            let zero32 = self.b.iconst(Type::I32, 0);
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let sz = self.b.binary(BinaryOp::Iadd, l, one64);
            let buf = self.b.call(alloc_fn, &[sz, one64], &[Type::Ptr])[0];
            let has_b = self.b.icmp(IntCC::Ne, l, zero64);
            let cp = self.b.create_block();
            let after = self.b.create_block();
            self.b.brif(has_b, cp, &[], after, &[]);
            self.b.switch_to_block(cp);
            self.b.memcpy(buf, p, l);
            self.b.jump(after, &[]);
            self.b.switch_to_block(after);
            let lp = self.b.cast(CastOp::Bitcast, Type::Ptr, l);
            let nul = self.b.binary(BinaryOp::Iadd, buf, lp);
            self.b.store(MemFlags::aligned(1), zero8, nul, 0);
            let rc = self.b.call(access_fn, &[buf, zero32], &[Type::I32])[0];
            self.b.call(dealloc_fn, &[buf, sz, one64], &[]);
            let ok = self.b.icmp(IntCC::Eq, rc, zero32);
            return Ok(Some(V::Scalar(ok)));
        }
        if name == "to_string_lossy"
            && values.len() == 1
            && rk.is_ref()
            && let Some((p, l, None)) = self.extract_as_bytes_arg(values[0], expr)?
            && let Some(str_def) = self.world.prelude_def("String", true)
        {
            let str_ty = self.world.tys.adt(str_def, &[]);
            if let Some((fdef, _)) = self.world.ext_methods(str_ty, "from_utf8_lossy", false).first().copied() {
                let u8_slice = self.world.tys.slice(Tys::U8);
                let u8_slice_ref = self.world.tys.reference(u8_slice, false);
                if let Some(res) = self.call_std_non_generic_fn(fdef, &[(V::Pair(p, l), u8_slice_ref)], ret_ty, expr)? {
                    return Ok(Some(res));
                }
            }
        }
        if matches!(name.as_str(), "read_dir" | "read_link" | "canonicalize")
            && values.len() == 1
            && rk.is_ref()
            && let Some(p_adt) = self.world.path_def("std::path::Path")
            && let Some((p, l, None)) = self.extract_as_bytes_arg(values[0], expr)?
        {
            let sys_name = match name.as_str() {
                "read_dir" => "std::sys::fs::read_dir",
                "read_link" => "std::sys::fs::read_link",
                _ => "std::sys::fs::canonicalize",
            };
            if let Some(fdef) = self.world.ext_def_by_path(sys_name) {
                let path_ty = self.world.tys.adt(p_adt, &[]);
                let path_ref = self.world.tys.reference(path_ty, false);
                if let Some(res) = self.call_std_non_generic_fn(fdef, &[(V::Pair(p, l), path_ref)], ret_ty, expr)? {
                    return Ok(Some(res));
                }
            }
        }
        if matches!(name.as_str(), "to_owned" | "clone")
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.kind(ret_ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(ret_ty)).as_str(),
                "std::path::PathBuf" | "std::ffi::os_str::OsString"
            )
            && let Some((p, l, None)) = self.extract_as_bytes_arg(values[0], expr)?
            && let Some(out) = self.alloc_vec_from_slice(p, l, ret_ty, expr)?
        {
            return Ok(Some(out));
        }
        if matches!(
            name.as_str(),
            "is_dir" | "is_file" | "is_symlink" | "is_block_device" | "is_char_device" | "is_fifo" | "is_socket"
        ) && values.len() == 1
            && rk.is_ref()
            && ret_ty == Tys::BOOL
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "std::fs::FileType"
            && self.lay(self.world.tys.inner(recv_ty))?.size == 4
        {
            let p = self.scalar(values[0].0, recv_ty)?;
            let mode = self.b.load(Type::I32, MemFlags::aligned(4), p, 0);
            let mask = self.b.iconst(Type::I32, 0o170000);
            let masked = self.b.binary(BinaryOp::Band, mode, mask);
            let want = match name.as_str() {
                "is_dir" => self.b.iconst(Type::I32, 0o040000),
                "is_file" => self.b.iconst(Type::I32, 0o100000),
                "is_block_device" => self.b.iconst(Type::I32, 0o060000),
                "is_char_device" => self.b.iconst(Type::I32, 0o020000),
                "is_fifo" => self.b.iconst(Type::I32, 0o010000),
                "is_socket" => self.b.iconst(Type::I32, 0o140000),
                _ => self.b.iconst(Type::I32, 0o120000),
            };
            return Ok(Some(V::Scalar(self.b.icmp(IntCC::Eq, masked, want))));
        }
        if name == "is_terminal"
            && values.len() == 1
            && rk.is_ref()
            && ret_ty == Tys::BOOL
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
        {
            let ip = self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty)));
            let fd_val = match ip.as_str() {
                "std::io::stdio::Stdin" | "std::io::stdio::StdinLock" => Some(self.b.iconst(Type::I32, 0)),
                "std::io::stdio::Stdout" | "std::io::stdio::StdoutLock" => Some(self.b.iconst(Type::I32, 1)),
                "std::io::stdio::Stderr" | "std::io::stdio::StderrLock" => Some(self.b.iconst(Type::I32, 2)),
                "std::fs::File" | "std::os::fd::owned::OwnedFd" | "std::os::fd::borrowed::BorrowedFd"
                    if self.lay(self.world.tys.inner(recv_ty))?.size == 4 =>
                {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    Some(self.b.load(Type::I32, MemFlags::aligned(4), p, 0))
                }
                _ => None,
            };
            if let Some(fd) = fd_val {
                let isatty_fn = self.ctx.get_or_declare_func(
                    self.module,
                    "isatty",
                    Signature::new(&[Type::I32], &[Type::I32]),
                    Linkage::Import,
                    Visibility::Default,
                );
                let rc = self.b.call(isatty_fn, &[fd], &[Type::I32])[0];
                let z = self.b.iconst(Type::I32, 0);
                return Ok(Some(V::Scalar(self.b.icmp(IntCC::Ne, rc, z))));
            }
        }
        if name == "as_fd" && values.len() == 1 && rk.is_ref() && self.lay(ret_ty)?.size == 4 {
            let mut rval = values[0].0;
            let mut rty = recv_ty;
            while self.world.tys.kind(rty).is_ref() && self.world.tys.kind(self.world.tys.inner(rty)).is_ref() {
                let p = self.scalar(rval, rty)?;
                rty = self.world.tys.inner(rty);
                rval = self.read(Place::Mem(p, None), rty)?;
            }
            let inner = self.world.tys.inner(rty);
            if self.world.tys.kind(inner) == K::Adt {
                let ip = self.world.path_small(self.world.tys.a(inner));
                if matches!(
                    ip.as_str(),
                    "std::os::fd::owned::OwnedFd"
                        | "std::os::fd::owned::BorrowedFd"
                        | "std::os::fd::borrowed::BorrowedFd"
                        | "std::fs::File"
                        | "std::net::tcp::TcpListener"
                        | "std::net::tcp::TcpStream"
                        | "std::net::udp::UdpSocket"
                        | "std::os::unix::net::listener::UnixListener"
                        | "std::os::unix::net::stream::UnixStream"
                        | "std::os::unix::net::datagram::UnixDatagram"
                        | "std::io::pipe::PipeReader"
                        | "std::io::pipe::PipeWriter"
                        | "std::process::ChildStdin"
                        | "std::process::ChildStdout"
                        | "std::process::ChildStderr"
                ) && self.lay(inner)?.size == 4
                {
                    let p = self.scalar(rval, rty)?;
                    let fd = self.b.load(Type::I32, MemFlags::aligned(4), p, 0);
                    let slot = self.slot(4, 4)?;
                    self.b.store(MemFlags::aligned(4), fd, slot, 0);
                    return self.canonical_owned(slot, ret_ty).map(Some);
                }
                if matches!(
                    ip.as_str(),
                    "std::io::stdio::Stdin"
                        | "std::io::stdio::Stdout"
                        | "std::io::stdio::Stderr"
                        | "std::io::stdio::StdinLock"
                        | "std::io::stdio::StdoutLock"
                        | "std::io::stdio::StderrLock"
                ) {
                    let fd_num = if ip.contains("Stdin") {
                        0u128
                    } else if ip.contains("Stdout") {
                        1u128
                    } else {
                        2u128
                    };
                    let fd = self.b.iconst(Type::I32, fd_num);
                    let slot = self.slot(4, 4)?;
                    self.b.store(MemFlags::aligned(4), fd, slot, 0);
                    return self.canonical_owned(slot, ret_ty).map(Some);
                }
                if let Some(ra) = self.rc_arc_layout(inner)?
                    && !ra.is_dyn
                    && ra.slice_elem_ty.is_none()
                    && self.world.tys.kind(ra.elem_ty) == K::Adt
                    && matches!(
                        self.world.path_small(self.world.tys.a(ra.elem_ty)).as_str(),
                        "std::os::fd::owned::OwnedFd" | "std::fs::File"
                    )
                    && self.lay(ra.elem_ty)?.size == 4
                {
                    let p = self.scalar(rval, rty)?;
                    let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), p, 0);
                    let data_ptr = self.ptr_add(inner_ptr, ra.data_off);
                    let fd = self.b.load(Type::I32, MemFlags::aligned(4), data_ptr, 0);
                    let slot = self.slot(4, 4)?;
                    self.b.store(MemFlags::aligned(4), fd, slot, 0);
                    return self.canonical_owned(slot, ret_ty).map(Some);
                }
                if rty != recv_ty
                    && let Some(as_fd_trait) = self
                        .world
                        .path_def("std::os::fd::owned::AsFd")
                        .or_else(|| self.world.path_def("std::os::fd::AsFd"))
                    && let Some(as_fd_fn) = self.world.trait_method(as_fd_trait, "as_fd")
                    && let Some((impl_fn, rlist)) = self.world.resolve_trait_call(as_fd_fn, &[inner])
                {
                    let rargs = self.world.tys.tuple(&rlist);
                    if !self.world.ext.def_src.contains_key(&impl_fn) || self.world.ext_mono(impl_fn, rargs).is_some() {
                        let abi = self.abi_for(impl_fn, rargs, expr)?;
                        return self.call_args(&abi, &[(rval, rty)], ret_ty).map(Some);
                    }
                }
            }
        }
        if name == "into" && values.len() == 1 && rk == K::Adt && self.world.tys.kind(ret_ty) == K::Adt {
            let src_p = self.world.path_small(self.world.tys.a(recv_ty));
            let dst_p = self.world.path_small(self.world.tys.a(ret_ty));
            if matches!(src_p.as_str(), "core::io::error::ErrorKind" | "std::io::error::ErrorKind")
                && matches!(dst_p.as_str(), "core::io::error::Error" | "std::io::error::Error")
            {
                let kind = self.scalar(values[0].0, recv_ty)?;
                return Ok(Some(self.simple_io_error_value(kind)));
            }
            if matches!(
                src_p.as_str(),
                "std::fs::File"
                    | "std::io::pipe::PipeReader"
                    | "std::io::pipe::PipeWriter"
                    | "std::os::fd::owned::OwnedFd"
                    | "std::net::tcp::TcpListener"
                    | "std::net::tcp::TcpStream"
                    | "std::process::ChildStdin"
                    | "std::process::ChildStdout"
                    | "std::process::ChildStderr"
            ) && self.lay(recv_ty)?.size == 4
            {
                if matches!(
                    dst_p.as_str(),
                    "std::fs::File" | "std::io::pipe::PipeReader" | "std::io::pipe::PipeWriter" | "std::os::fd::owned::OwnedFd"
                ) && self.lay(ret_ty)?.size == 4
                {
                    let sp = self.spill(values[0].0, recv_ty)?;
                    let sa = self.place_addr(sp, recv_ty, expr)?;
                    return self.canonical_owned(sa, ret_ty).map(Some);
                }
                if dst_p == "std::process::Stdio" {
                    let stdio_adt = self.world.tys.a(ret_ty);
                    self.world.load_adt(stdio_adt);
                    let (_, ftys) = self.field_layout(ret_ty, NONE)?;
                    if !ftys.is_empty()
                        && self.world.tys.kind(ftys[0]) == K::Adt
                        && let Some(fd_v) = self.adt_variant_by_name(self.world.tys.a(ftys[0]), "Fd")
                    {
                        let sp = self.spill(values[0].0, recv_ty)?;
                        let sa = self.place_addr(sp, recv_ty, expr)?;
                        let raw_fd = self.b.load(Type::I32, MemFlags::aligned(4), sa, 0);
                        let inner_v = self.construct(ftys[0], fd_v, &[V::Scalar(raw_fd)])?;
                        return self.construct(ret_ty, stdio_adt, &[inner_v]).map(Some);
                    }
                }
            }
        }
        if matches!((name.as_str(), values.len()), ("connect", 2) | ("send_to", 3))
            && let [socket, data @ .., addr] = values
            && rk == K::Ref
            && let socket_ty = self.world.tys.inner(socket.1)
            && self.world.tys.kind(socket_ty) == K::Adt
            && self.world.path_eq(self.world.tys.a(socket_ty), "std::net::udp::UdpSocket")
            && self.world.tys.kind(addr.1) == K::Adt
            && self.world.path_eq(self.world.tys.a(addr.1), "core::net::socket_addr::SocketAddr")
        {
            return self.try_udp_operation(*socket, data.first().copied(), *addr, ret_ty, expr);
        }
        if name == "incoming"
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "std::net::tcp::TcpListener"
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "std::net::tcp::Incoming"
        {
            let p = self.scalar(values[0].0, recv_ty)?;
            let slot = self.slot(8, 8)?;
            self.b.store(MemFlags::aligned(8), p, slot, 0);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "recursive"
            && values.len() == 2
            && rk == K::RefMut
            && ret_ty == recv_ty
            && values[1].1 == Tys::BOOL
            && let db_ty = self.world.tys.inner(recv_ty)
            && self.world.tys.kind(db_ty) == K::Adt
            && self.world.path_eq(self.world.tys.a(db_ty), "std::fs::DirBuilder")
            && let Some((offset, Tys::BOOL)) = self.field_offset_by_name(db_ty, "recursive")?
        {
            let base = self.scalar(values[0].0, recv_ty)?;
            let flag = self.ptr_add(base, offset);
            self.store(Place::Mem(flag, None), values[1].0, Tys::BOOL)?;
            return Ok(Some(values[0].0));
        }
        if name == "mode"
            && values.len() == 2
            && rk == K::RefMut
            && values[1].1 == Tys::U32
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "std::fs::DirBuilder"
            && ret_ty == recv_ty
        {
            let db_ty = self.world.tys.inner(recv_ty);
            if let Some((in_off, in_ty)) = self.field_offset_by_name(db_ty, "inner")?
                && let Some((mode_rel, _)) = self.field_offset_by_name(in_ty, "mode")?
            {
                let base = self.scalar(values[0].0, recv_ty)?;
                let mode_v = self.scalar(values[1].0, Tys::U32)?;
                self.b.store(MemFlags::aligned(4), mode_v, base, (in_off + mode_rel) as i32);
                return Ok(Some(values[0].0));
            }
        }
        if name == "create"
            && values.len() == 2
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "std::fs::DirBuilder"
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty).len() == 2
            && let Some((p, l, drop_p)) = self.extract_as_bytes_arg(values[1], expr)?
        {
            let db_ty = self.world.tys.inner(recv_ty);
            if let Some(p_adt) = self.world.path_def("std::path::Path")
                && let Some((mdef, _)) = self.world.ext_methods(db_ty, "_create", true).first().copied()
            {
                let p_adt_ty = self.world.tys.adt(p_adt, &[]);
                let path_ref = self.world.tys.reference(p_adt_ty, false);
                if let Some(res) = self.call_std_non_generic_fn(mdef, &[values[0], (V::Pair(p, l), path_ref)], ret_ty, expr)? {
                    self.drop_temp_arg(drop_p)?;
                    return Ok(Some(res));
                }
            }
            let res_def = self.world.tys.a(ret_ty);
            let err_ty = self.world.tys.arg(ret_ty, 1);
            if let (Some(ok_v), Some(err_v)) = (self.adt_variant_by_name(res_def, "Ok"), self.adt_variant_by_name(res_def, "Err"))
                && let Some((in_off, in_ty)) = self.field_offset_by_name(db_ty, "inner")?
                && let Some((mode_rel, _)) = self.field_offset_by_name(in_ty, "mode")?
            {
                let base = self.scalar(values[0].0, recv_ty)?;
                let mode_v = self.b.load(Type::I32, MemFlags::aligned(4), base, (in_off + mode_rel) as i32);
                let mkdir_fn = self.ctx.get_or_declare_func(
                    self.module,
                    "mkdir",
                    Signature::new(&[Type::Ptr, Type::I32], &[Type::I32]),
                    Linkage::Import,
                    Visibility::Default,
                );
                let alloc_fn = self.alloc_import("__rust_alloc");
                let dealloc_fn = self.alloc_import("__rust_dealloc");
                if let (Some(af), Some(df)) = (alloc_fn, dealloc_fn) {
                    let one64 = self.b.iconst(Type::I64, 1);
                    let csz = self.b.binary(BinaryOp::Iadd, l, one64);
                    let cbuf = self.b.call(af, &[csz, one64], &[Type::Ptr])[0];
                    self.b.memcpy(cbuf, p, l);
                    let lp = self.b.cast(CastOp::Bitcast, Type::Ptr, l);
                    let end = self.b.binary(BinaryOp::Iadd, cbuf, lp);
                    let z8 = self.b.iconst(Type::I8, 0);
                    self.b.store(MemFlags::aligned(1), z8, end, 0);
                    let rc = self.b.call(mkdir_fn, &[cbuf, mode_v], &[Type::I32])[0];
                    let _ = self.b.call(df, &[cbuf, csz, one64], &[]);
                    let z32 = self.b.iconst(Type::I32, 0);
                    let ok = self.b.icmp(IntCC::Eq, rc, z32);
                    let dest = self.dest(ret_ty)?;
                    let ok_bb = self.b.create_block();
                    let err_bb = self.b.create_block();
                    let join_bb = self.b.create_block();
                    self.b.brif(ok, ok_bb, &[], err_bb, &[]);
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
                    self.drop_temp_arg(drop_p)?;
                    return match dest {
                        Some(d) => self.read(d, ret_ty).map(Some),
                        None => Ok(Some(V::Zst)),
                    };
                }
            }
        }
        if name == "into_os_string"
            && values.len() == 1
            && rk == K::Adt
            && self.world.path_small(self.world.tys.a(recv_ty)) == "std::path::PathBuf"
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "std::ffi::os_str::OsString"
            && self.lay(recv_ty)?.size == self.lay(ret_ty)?.size
        {
            let place = self.spill(values[0].0, recv_ty)?;
            let addr = self.place_addr(place, recv_ty, expr)?;
            return self.canonical_owned(addr, ret_ty).map(Some);
        }
        if name == "into"
            && values.len() == 1
            && rk == K::Adt
            && self.world.tys.kind(ret_ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(recv_ty)).as_str(),
                "std::ffi::os_str::OsString" | "std::path::PathBuf"
            )
            && matches!(
                self.world.path_small(self.world.tys.a(ret_ty)).as_str(),
                "std::ffi::os_str::OsString" | "std::path::PathBuf"
            )
            && self.lay(recv_ty)?.size == self.lay(ret_ty)?.size
        {
            let place = self.spill(values[0].0, recv_ty)?;
            let addr = self.place_addr(place, recv_ty, expr)?;
            return self.canonical_owned(addr, ret_ty).map(Some);
        }
        if name == "set_mode"
            && values.len() == 2
            && rk == K::RefMut
            && values[1].1 == Tys::U32
            && ret_ty == Tys::UNIT
            && let permissions = self.world.tys.inner(recv_ty)
            && self.world.tys.kind(permissions) == K::Adt
            && self.world.path_eq(self.world.tys.a(permissions), "std::fs::Permissions")
            && self.lay(permissions)?.size == 4
            && self.lay(permissions)?.align == 4
        {
            let ptr = self.scalar(values[0].0, recv_ty)?;
            self.store(Place::Mem(ptr, None), values[1].0, Tys::U32)?;
            return Ok(Some(V::Zst));
        }
        if name == "mode"
            && values.len() == 1
            && rk.is_ref()
            && ret_ty == Tys::U32
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self
                .world
                .path_eq(self.world.tys.a(self.world.tys.inner(recv_ty)), "std::fs::Permissions")
            && self.lay(self.world.tys.inner(recv_ty))?.size == 4
        {
            let p = self.scalar(values[0].0, recv_ty)?;
            let mode = self.b.load(Type::I32, MemFlags::aligned(4), p, 0);
            return Ok(Some(V::Scalar(mode)));
        }
        if matches!(name.as_str(), "size" | "align") && values.len() == 1 && ret_ty == Tys::USIZE && {
            let l_ty = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            self.world.tys.kind(l_ty) == K::Adt && self.world.path_eq(self.world.tys.a(l_ty), "core::alloc::layout::Layout")
        } {
            let layout_ty = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            let la = if rk.is_ref() {
                self.scalar(values[0].0, recv_ty)?
            } else {
                let lp = self.spill(values[0].0, layout_ty)?;
                self.place_addr(lp, layout_ty, expr)?
            };
            let (field_name, default_off) = if name == "size" { ("size", 0u64) } else { ("align", 8u64) };
            let off = self.field_offset_by_name(layout_ty, field_name)?.map_or(default_off, |(o, _)| o);
            let val = self.b.load(Type::I64, MemFlags::aligned(8), la, off as i32);
            return Ok(Some(V::Scalar(val)));
        }
        if matches!(
            name.as_str(),
            "ino"
                | "dev"
                | "rdev"
                | "blksize"
                | "len"
                | "size"
                | "is_file"
                | "is_dir"
                | "is_symlink"
                | "mtime"
                | "mtime_nsec"
                | "ctime"
                | "ctime_nsec"
                | "atime"
                | "atime_nsec"
                | "nlink"
                | "mode"
                | "uid"
                | "gid"
                | "blocks"
                | "permissions"
                | "file_type"
        ) && values.len() == 1
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self
                .world
                .path_eq(self.world.tys.a(self.world.tys.inner(recv_ty)), "std::fs::Metadata")
        {
            let field_nm = match name.as_str() {
                "ino" => "st_ino",
                "dev" => "st_dev",
                "rdev" => "st_rdev",
                "blksize" => "st_blksize",
                "len" | "size" => "st_size",
                "is_file" | "is_dir" | "is_symlink" | "mode" | "permissions" | "file_type" => "st_mode",
                "mtime" => "st_mtime",
                "mtime_nsec" => "st_mtime_nsec",
                "ctime" => "st_ctime",
                "ctime_nsec" => "st_ctime_nsec",
                "atime" => "st_atime",
                "atime_nsec" => "st_atime_nsec",
                "nlink" => "st_nlink",
                "uid" => "st_uid",
                "blocks" => "st_blocks",
                _ => "st_gid",
            };
            let meta_ty = self.world.tys.inner(recv_ty);
            let p = self.scalar(values[0].0, recv_ty)?;
            let mut cur_off = 0u64;
            let mut cur_ty = meta_ty;
            let mut found = None;
            for _ in 0..6 {
                if let Some((off, fty)) = self.field_offset_by_name(cur_ty, field_nm)? {
                    found = Some((cur_off + off, fty));
                    break;
                }
                if self.world.tys.kind(cur_ty) != K::Adt {
                    break;
                }
                let adt = self.world.tys.a(cur_ty);
                self.world.load_adt(adt);
                let (fl, ftys) = self.field_layout(cur_ty, NONE)?;
                if ftys.is_empty() {
                    break;
                }
                cur_off += fl.offsets[0];
                cur_ty = ftys[0];
            }
            if let Some((f_off, _)) = found {
                if matches!(name.as_str(), "is_file" | "is_dir" | "is_symlink") && ret_ty == Tys::BOOL {
                    let mode = self.b.load(Type::I32, MemFlags::aligned(4), p, f_off as i32);
                    let mask = self.b.iconst(Type::I32, 0o170000);
                    let masked = self.b.binary(BinaryOp::Band, mode, mask);
                    let want = match name.as_str() {
                        "is_dir" => self.b.iconst(Type::I32, 0o040000),
                        "is_file" => self.b.iconst(Type::I32, 0o100000),
                        _ => self.b.iconst(Type::I32, 0o120000),
                    };
                    return Ok(Some(V::Scalar(self.b.icmp(IntCC::Eq, masked, want))));
                }
                if matches!(name.as_str(), "permissions" | "file_type")
                    && self.world.tys.kind(ret_ty) == K::Adt
                    && matches!(
                        self.world.path_small(self.world.tys.a(ret_ty)).as_str(),
                        "std::fs::Permissions" | "std::fs::FileType"
                    )
                    && self.lay(ret_ty)?.size == 4
                {
                    let mode = self.b.load(Type::I32, MemFlags::aligned(4), p, f_off as i32);
                    let slot = self.slot(4, 4)?;
                    self.b.store(MemFlags::aligned(4), mode, slot, 0);
                    return self.canonical_owned(slot, ret_ty).map(Some);
                }
                if matches!(self.world.tys.kind(ret_ty), K::U32 | K::I32) {
                    let v = self.b.load(Type::I32, MemFlags::aligned(4), p, f_off as i32);
                    return Ok(Some(V::Scalar(v)));
                }
                if matches!(self.world.tys.kind(ret_ty), K::U64 | K::I64) {
                    let v = self.b.load(Type::I64, MemFlags::aligned(8), p, f_off as i32);
                    return Ok(Some(V::Scalar(v)));
                }
            }
        }
        if name == "as_raw_fd" && values.len() == 1 && rk.is_ref() && ret_ty == Tys::I32 {
            let mut rval = values[0].0;
            let mut rty = recv_ty;
            while self.world.tys.kind(rty).is_ref() && self.world.tys.kind(self.world.tys.inner(rty)).is_ref() {
                let p = self.scalar(rval, rty)?;
                rty = self.world.tys.inner(rty);
                rval = self.read(Place::Mem(p, None), rty)?;
            }
            let inner = self.world.tys.inner(rty);
            if self.world.tys.kind(inner) == K::Adt {
                let ip = self.world.path_small(self.world.tys.a(inner));
                if matches!(
                    ip.as_str(),
                    "std::fs::File"
                        | "std::net::tcp::TcpListener"
                        | "std::net::tcp::TcpStream"
                        | "std::net::udp::UdpSocket"
                        | "std::os::unix::net::listener::UnixListener"
                        | "std::os::unix::net::stream::UnixStream"
                        | "std::os::unix::net::datagram::UnixDatagram"
                        | "std::os::fd::owned::OwnedFd"
                        | "std::os::fd::owned::BorrowedFd"
                        | "std::os::fd::borrowed::BorrowedFd"
                        | "std::io::pipe::PipeWriter"
                        | "std::io::pipe::PipeReader"
                        | "std::process::ChildStdin"
                        | "std::process::ChildStdout"
                        | "std::process::ChildStderr"
                ) && self.lay(inner)?.size == 4
                {
                    let p = self.scalar(rval, rty)?;
                    let fd = self.b.load(Type::I32, MemFlags::aligned(4), p, 0);
                    return Ok(Some(V::Scalar(fd)));
                }
                if matches!(
                    ip.as_str(),
                    "std::io::stdio::Stdin"
                        | "std::io::stdio::Stdout"
                        | "std::io::stdio::Stderr"
                        | "std::io::stdio::StdinLock"
                        | "std::io::stdio::StdoutLock"
                        | "std::io::stdio::StderrLock"
                ) {
                    let fd_num = if ip.contains("Stdin") {
                        0u128
                    } else if ip.contains("Stdout") {
                        1u128
                    } else {
                        2u128
                    };
                    return Ok(Some(V::Scalar(self.b.iconst(Type::I32, fd_num))));
                }
                if let Some(ra) = self.rc_arc_layout(inner)?
                    && !ra.is_dyn
                    && ra.slice_elem_ty.is_none()
                    && self.world.tys.kind(ra.elem_ty) == K::Adt
                    && matches!(
                        self.world.path_small(self.world.tys.a(ra.elem_ty)).as_str(),
                        "std::os::fd::owned::OwnedFd" | "std::fs::File"
                    )
                    && self.lay(ra.elem_ty)?.size == 4
                {
                    let p = self.scalar(rval, rty)?;
                    let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), p, 0);
                    let data_ptr = self.ptr_add(inner_ptr, ra.data_off);
                    let fd = self.b.load(Type::I32, MemFlags::aligned(4), data_ptr, 0);
                    return Ok(Some(V::Scalar(fd)));
                }
            }
        }
        if name == "into_raw_fd"
            && values.len() == 1
            && ret_ty == Tys::I32
            && self.is_owned_fd_type(recv_ty)
            && self.lay(recv_ty)?.size == 4
        {
            let place = self.spill(values[0].0, recv_ty)?;
            let p = self.place_addr(place, recv_ty, expr)?;
            let fd = self.b.load(Type::I32, MemFlags::aligned(4), p, 0);
            return Ok(Some(V::Scalar(fd)));
        }
        if matches!(name.as_str(), "success" | "signal" | "code")
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "std::process::ExitStatus"
            && self.lay(self.world.tys.inner(recv_ty))?.size == 4
        {
            let p = self.scalar(values[0].0, recv_ty)?;
            let raw = self.b.load(Type::I32, MemFlags::aligned(4), p, 0);
            let zero32 = self.b.iconst(Type::I32, 0);
            if name == "success" && ret_ty == Tys::BOOL {
                return Ok(Some(V::Scalar(self.b.icmp(IntCC::Eq, raw, zero32))));
            }
            if let Some(opt_def) = self.world.prelude_def("Option", true)
                && self.world.tys.kind(ret_ty) == K::Adt
                && self.world.tys.a(ret_ty) == opt_def
                && self.world.tys.args_of(ret_ty) == [Tys::I32]
                && let (Some(some_v), Some(none_v)) = (self.adt_variant_by_name(opt_def, "Some"), self.adt_variant_by_name(opt_def, "None"))
            {
                let mask7f = self.b.iconst(Type::I32, 0x7f);
                let sig = self.b.binary(BinaryOp::Band, raw, mask7f);
                let (is_some, val32) = if name == "signal" {
                    let nz = self.b.icmp(IntCC::Ne, sig, zero32);
                    let not7f = self.b.icmp(IntCC::Ne, sig, mask7f);
                    (self.b.binary(BinaryOp::Band, nz, not7f), sig)
                } else {
                    let is_exited = self.b.icmp(IntCC::Eq, sig, zero32);
                    let sh8 = self.b.iconst(Type::I32, 8);
                    let shifted = self.b.binary(BinaryOp::Ushr, raw, sh8);
                    let mff = self.b.iconst(Type::I32, 0xff);
                    let code_v = self.b.binary(BinaryOp::Band, shifted, mff);
                    (is_exited, code_v)
                };
                let dest = self.dest(ret_ty)?;
                let ok_bb = self.b.create_block();
                let none_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(is_some, ok_bb, &[], none_bb, &[]);
                self.b.switch_to_block(ok_bb);
                let sv = self.construct(ret_ty, some_v, &[V::Scalar(val32)])?;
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
        if name == "id"
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.kind(ret_ty) == K::U32
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "std::process::Child"
        {
            let child_ty = self.world.tys.inner(recv_ty);
            if let Some((h_off, h_ty)) = self.field_offset_by_name(child_ty, "handle")?
                && let Some((pid_off, _)) = self.field_offset_by_name(h_ty, "pid")?
            {
                let p = self.scalar(values[0].0, recv_ty)?;
                let pid = self.b.load(Type::I32, MemFlags::aligned(4), p, (h_off + pid_off) as i32);
                return Ok(Some(V::Scalar(pid)));
            }
        }
        if name == "process_group"
            && values.len() == 2
            && rk == K::RefMut
            && values[1].1 == Tys::I32
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "std::process::Command"
        {
            let cmd_ty = self.world.tys.inner(recv_ty);
            if let Some((in_off, in_ty)) = self.field_offset_by_name(cmd_ty, "inner")?
                && let Some((pg_off, pg_ty)) = self.field_offset_by_name(in_ty, "pgroup")?
                && let Some(opt_def) = self.world.prelude_def("Option", true)
                && self.world.tys.kind(pg_ty) == K::Adt
                && self.world.tys.a(pg_ty) == opt_def
                && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
            {
                let self_p = self.scalar(values[0].0, recv_ty)?;
                let pg_ptr = self.ptr_add(self_p, in_off + pg_off);
                let sv = self.construct(pg_ty, some_v, &[values[1].0])?;
                self.store(Place::Mem(pg_ptr, None), sv, pg_ty)?;
                return Ok(Some(V::Scalar(self_p)));
            }
        }
        if matches!(
            name.as_str(),
            "as_secs"
                | "subsec_nanos"
                | "subsec_millis"
                | "subsec_micros"
                | "as_millis"
                | "as_micros"
                | "as_nanos"
                | "as_secs_f64"
                | "as_secs_f32"
        ) && values.len() == 1
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "core::time::Duration"
        {
            let dur_ty = self.world.tys.inner(recv_ty);
            if let Some((secs_off, _)) = self.field_offset_by_name(dur_ty, "secs")?
                && let Some((nanos_off, _)) = self.field_offset_by_name(dur_ty, "nanos")?
            {
                let p = self.scalar(values[0].0, recv_ty)?;
                let secs = self.b.load(Type::I64, MemFlags::aligned(8), p, secs_off as i32);
                let nanos32 = self.b.load(Type::I32, MemFlags::aligned(4), p, nanos_off as i32);
                let nanos64 = self.b.cast(CastOp::Zext, Type::I64, nanos32);
                if name == "as_secs" && self.world.tys.kind(ret_ty) == K::U64 {
                    return Ok(Some(V::Scalar(secs)));
                }
                if name == "subsec_nanos" && ret_ty == Tys::U32 {
                    return Ok(Some(V::Scalar(nanos32)));
                }
                if name == "subsec_millis" && ret_ty == Tys::U32 {
                    let m = self.b.iconst(Type::I32, 1_000_000);
                    return Ok(Some(V::Scalar(self.b.binary(BinaryOp::Udiv, nanos32, m))));
                }
                if name == "subsec_micros" && ret_ty == Tys::U32 {
                    let m = self.b.iconst(Type::I32, 1_000);
                    return Ok(Some(V::Scalar(self.b.binary(BinaryOp::Udiv, nanos32, m))));
                }
                if name == "as_secs_f64" && self.world.tys.kind(ret_ty) == K::F64 {
                    let sf = self.b.cast(CastOp::UtoF, Type::F64, secs);
                    let nf = self.b.cast(CastOp::UtoF, Type::F64, nanos64);
                    let bil = self.b.f64const(1_000_000_000.0);
                    let frac = self.b.binary(BinaryOp::Fdiv, nf, bil);
                    let sum = self.b.binary(BinaryOp::Fadd, sf, frac);
                    return Ok(Some(V::Scalar(sum)));
                }
                if name == "as_secs_f32" && self.world.tys.kind(ret_ty) == K::F32 {
                    let sf = self.b.cast(CastOp::UtoF, Type::F32, secs);
                    let nf = self.b.cast(CastOp::UtoF, Type::F32, nanos64);
                    let bil = self.b.f32const(1_000_000_000.0);
                    let frac = self.b.binary(BinaryOp::Fdiv, nf, bil);
                    let sum = self.b.binary(BinaryOp::Fadd, sf, frac);
                    return Ok(Some(V::Scalar(sum)));
                }
                if matches!(name.as_str(), "as_nanos" | "as_micros" | "as_millis") && self.world.tys.kind(ret_ty) == K::U128 {
                    let scale = match name.as_str() {
                        "as_nanos" => 1_000_000_000u64,
                        "as_micros" => 1_000_000u64,
                        _ => 1_000u64,
                    };
                    let extra = match name.as_str() {
                        "as_nanos" => nanos64,
                        "as_micros" => {
                            let m = self.b.iconst(Type::I64, 1_000);
                            self.b.binary(BinaryOp::Udiv, nanos64, m)
                        }
                        _ => {
                            let m = self.b.iconst(Type::I64, 1_000_000);
                            self.b.binary(BinaryOp::Udiv, nanos64, m)
                        }
                    };
                    let mask32 = self.b.iconst(Type::I64, 0xffff_ffff);
                    let sh32 = self.b.iconst(Type::I64, 32);
                    let sc = self.b.iconst(Type::I64, scale as u128);
                    let s_lo = self.b.binary(BinaryOp::Band, secs, mask32);
                    let s_hi = self.b.binary(BinaryOp::Ushr, secs, sh32);
                    let p0 = self.b.binary(BinaryOp::Imul, s_lo, sc);
                    let p1 = self.b.binary(BinaryOp::Imul, s_hi, sc);
                    let p0_hi = self.b.binary(BinaryOp::Ushr, p0, sh32);
                    let p0_lo = self.b.binary(BinaryOp::Band, p0, mask32);
                    let mid = self.b.binary(BinaryOp::Iadd, p1, p0_hi);
                    let mid_lo = self.b.binary(BinaryOp::Ishl, mid, sh32);
                    let prod_lo = self.b.binary(BinaryOp::Bor, mid_lo, p0_lo);
                    let prod_hi = self.b.binary(BinaryOp::Ushr, mid, sh32);
                    let lo = self.b.binary(BinaryOp::Iadd, prod_lo, extra);
                    let carry_b = self.b.icmp(IntCC::Ult, lo, prod_lo);
                    let carry = self.b.cast(CastOp::Zext, Type::I64, carry_b);
                    let hi = self.b.binary(BinaryOp::Iadd, prod_hi, carry);
                    let slot = self.slot(16, 8)?;
                    self.b.store(MemFlags::aligned(8), lo, slot, 0);
                    self.b.store(MemFlags::aligned(8), hi, slot, 8);
                    return self.canonical_owned(slot, ret_ty).map(Some);
                }
            }
        }
        if matches!(
            name.as_str(),
            "ln" | "log2"
                | "exp"
                | "sin"
                | "sqrt"
                | "round"
                | "floor"
                | "ceil"
                | "powi"
                | "powf"
                | "abs"
                | "to_bits"
                | "classify"
                | "is_nan"
                | "is_finite"
                | "is_infinite"
                | "min"
                | "max"
                | "clamp"
                | "total_cmp"
                | "mul_add"
                | "trunc"
                | "fract"
                | "round_ties_even"
                | "is_sign_negative"
                | "is_sign_positive"
                | "copysign"
        ) {
            let f_ty = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            let fk = self.world.tys.kind(f_ty);
            if matches!(fk, K::F32 | K::F64) {
                let is_f32 = fk == K::F32;
                let ir_f = if is_f32 { Type::F32 } else { Type::F64 };
                let ir_i = if is_f32 { Type::I32 } else { Type::I64 };
                let fv = if rk.is_ref() {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    self.b.load(ir_f, MemFlags::aligned(if is_f32 { 4 } else { 8 }), p, 0)
                } else {
                    self.scalar(values[0].0, recv_ty)?
                };
                if values.len() == 1
                    && matches!(name.as_str(), "ln" | "log2" | "exp" | "sin" | "sqrt" | "round" | "floor" | "ceil")
                    && ret_ty == f_ty
                {
                    let cname = match (name.as_str(), is_f32) {
                        ("ln", false) => "log",
                        ("ln", true) => "logf",
                        ("log2", false) => "log2",
                        ("log2", true) => "log2f",
                        ("exp", false) => "exp",
                        ("exp", true) => "expf",
                        ("sin", false) => "sin",
                        ("sin", true) => "sinf",
                        ("sqrt", false) => "sqrt",
                        ("sqrt", true) => "sqrtf",
                        ("round", false) => "round",
                        ("round", true) => "roundf",
                        ("floor", false) => "floor",
                        ("floor", true) => "floorf",
                        ("ceil", false) => "ceil",
                        _ => "ceilf",
                    };
                    let f = self.ctx.get_or_declare_func(
                        self.module,
                        cname,
                        Signature::new(&[ir_f], &[ir_f]),
                        Linkage::Import,
                        Visibility::Default,
                    );
                    return Ok(Some(V::Scalar(self.b.call(f, &[fv], &[ir_f])[0])));
                }
                if values.len() == 2 && name == "powi" && values[1].1 == Tys::I32 && ret_ty == f_ty {
                    let n = self.scalar(values[1].0, Tys::I32)?;
                    let nf = self.b.cast(CastOp::StoF, ir_f, n);
                    let cname = if is_f32 { "powf" } else { "pow" };
                    let f = self.ctx.get_or_declare_func(
                        self.module,
                        cname,
                        Signature::new(&[ir_f, ir_f], &[ir_f]),
                        Linkage::Import,
                        Visibility::Default,
                    );
                    return Ok(Some(V::Scalar(self.b.call(f, &[fv, nf], &[ir_f])[0])));
                }
                if values.len() == 2 && name == "powf" && values[1].1 == f_ty && ret_ty == f_ty {
                    let y = self.scalar(values[1].0, f_ty)?;
                    let cname = if is_f32 { "powf" } else { "pow" };
                    let f = self.ctx.get_or_declare_func(
                        self.module,
                        cname,
                        Signature::new(&[ir_f, ir_f], &[ir_f]),
                        Linkage::Import,
                        Visibility::Default,
                    );
                    return Ok(Some(V::Scalar(self.b.call(f, &[fv, y], &[ir_f])[0])));
                }
                if values.len() == 1 && name == "abs" && ret_ty == f_ty {
                    let bits = self.b.cast(CastOp::Bitcast, ir_i, fv);
                    let mask = self.b.iconst(ir_i, if is_f32 { 0x7fff_ffff } else { 0x7fff_ffff_ffff_ffff });
                    let cleared = self.b.binary(BinaryOp::Band, bits, mask);
                    return Ok(Some(V::Scalar(self.b.cast(CastOp::Bitcast, ir_f, cleared))));
                }
                if values.len() == 1 && name == "to_bits" {
                    return Ok(Some(V::Scalar(self.b.cast(CastOp::Bitcast, ir_i, fv))));
                }
                if values.len() == 1 && name == "trunc" && ret_ty == f_ty {
                    return Ok(Some(V::Scalar(self.b.unary(nanorust_ir::UnaryOp::Ftrunc, fv))));
                }
                if values.len() == 1 && name == "fract" && ret_ty == f_ty {
                    let t = self.b.unary(nanorust_ir::UnaryOp::Ftrunc, fv);
                    return Ok(Some(V::Scalar(self.b.binary(BinaryOp::Fsub, fv, t))));
                }
                if values.len() == 1 && name == "round_ties_even" && ret_ty == f_ty {
                    return Ok(Some(V::Scalar(self.b.unary(nanorust_ir::UnaryOp::Nearest, fv))));
                }
                if values.len() == 1 && matches!(name.as_str(), "is_sign_negative" | "is_sign_positive") && ret_ty == Tys::BOOL {
                    let bits = self.b.cast(CastOp::Bitcast, ir_i, fv);
                    let zero = self.b.iconst(ir_i, 0);
                    let cc = if name == "is_sign_negative" { IntCC::Slt } else { IntCC::Sge };
                    return Ok(Some(V::Scalar(self.b.icmp(cc, bits, zero))));
                }
                if values.len() == 2 && name == "copysign" && values[1].1 == f_ty && ret_ty == f_ty {
                    let sv = self.scalar(values[1].0, f_ty)?;
                    let ab = self.b.cast(CastOp::Bitcast, ir_i, fv);
                    let sb = self.b.cast(CastOp::Bitcast, ir_i, sv);
                    let sm: u128 = if is_f32 { 0x8000_0000 } else { 0x8000_0000_0000_0000 };
                    let mm: u128 = if is_f32 { 0x7fff_ffff } else { 0x7fff_ffff_ffff_ffff };
                    let sm_c = self.b.iconst(ir_i, sm);
                    let mm_c = self.b.iconst(ir_i, mm);
                    let mag = self.b.binary(BinaryOp::Band, ab, mm_c);
                    let sgn = self.b.binary(BinaryOp::Band, sb, sm_c);
                    let comb = self.b.binary(BinaryOp::Bor, mag, sgn);
                    return Ok(Some(V::Scalar(self.b.cast(CastOp::Bitcast, ir_f, comb))));
                }
                if values.len() == 3 && name == "mul_add" && values[1].1 == f_ty && values[2].1 == f_ty && ret_ty == f_ty {
                    let av = self.scalar(values[1].0, f_ty)?;
                    let bv = self.scalar(values[2].0, f_ty)?;
                    let prod = self.b.binary(BinaryOp::Fmul, fv, av);
                    return Ok(Some(V::Scalar(self.b.binary(BinaryOp::Fadd, prod, bv))));
                }
                if values.len() == 1 && name == "classify" && self.world.tys.kind(ret_ty) == K::Adt {
                    let category = self.world.tys.a(ret_ty);
                    let mut variant = |name| -> R<Value> {
                        let def = self
                            .adt_variant_by_name(category, name)
                            .ok_or(crate::Error::Unsupported("FpCategory variant", expr))?;
                        let v = self.construct(ret_ty, def, &[])?;
                        self.scalar(v, ret_ty)
                    };
                    let nan = variant("Nan")?;
                    let infinite = variant("Infinite")?;
                    let zero = variant("Zero")?;
                    let subnormal = variant("Subnormal")?;
                    let normal = variant("Normal")?;
                    let bits = self.b.cast(CastOp::Bitcast, ir_i, fv);
                    let exp_mask = self.b.iconst(ir_i, if is_f32 { 0x7f80_0000 } else { 0x7ff0_0000_0000_0000 });
                    let frac_mask = self.b.iconst(ir_i, if is_f32 { 0x007f_ffff } else { 0x000f_ffff_ffff_ffff });
                    let exp = self.b.binary(BinaryOp::Band, bits, exp_mask);
                    let frac = self.b.binary(BinaryOp::Band, bits, frac_mask);
                    let z = self.b.iconst(ir_i, 0);
                    let no_frac = self.b.icmp(IntCC::Eq, frac, z);
                    let small = self.b.select(no_frac, zero, subnormal);
                    let special = self.b.select(no_frac, infinite, nan);
                    let no_exp = self.b.icmp(IntCC::Eq, exp, z);
                    let finite = self.b.select(no_exp, small, normal);
                    let full_exp = self.b.icmp(IntCC::Eq, exp, exp_mask);
                    return Ok(Some(V::Scalar(self.b.select(full_exp, special, finite))));
                }
                if values.len() == 1 && name == "is_nan" && ret_ty == Tys::BOOL {
                    return Ok(Some(V::Scalar(self.b.fcmp(FloatCC::Une, fv, fv))));
                }
                if values.len() == 1 && name == "is_finite" && ret_ty == Tys::BOOL {
                    let bits = self.b.cast(CastOp::Bitcast, ir_i, fv);
                    let exp_m = self.b.iconst(ir_i, if is_f32 { 0x7f80_0000 } else { 0x7ff0_0000_0000_0000 });
                    let masked = self.b.binary(BinaryOp::Band, bits, exp_m);
                    return Ok(Some(V::Scalar(self.b.icmp(IntCC::Ne, masked, exp_m))));
                }
                if values.len() == 1 && name == "is_infinite" && ret_ty == Tys::BOOL {
                    let bits = self.b.cast(CastOp::Bitcast, ir_i, fv);
                    let abs_m = self.b.iconst(ir_i, if is_f32 { 0x7fff_ffff } else { 0x7fff_ffff_ffff_ffff });
                    let exp_m = self.b.iconst(ir_i, if is_f32 { 0x7f80_0000 } else { 0x7ff0_0000_0000_0000 });
                    let masked = self.b.binary(BinaryOp::Band, bits, abs_m);
                    return Ok(Some(V::Scalar(self.b.icmp(IntCC::Eq, masked, exp_m))));
                }
                if values.len() == 2 && matches!(name.as_str(), "min" | "max") && values[1].1 == f_ty && ret_ty == f_ty {
                    let y = self.scalar(values[1].0, f_ty)?;
                    let a_nan = self.b.fcmp(FloatCC::Une, fv, fv);
                    let b_nan = self.b.fcmp(FloatCC::Une, y, y);
                    let cmp = self.b.fcmp(if name == "min" { FloatCC::Olt } else { FloatCC::Ogt }, fv, y);
                    let best = self.b.select(cmp, fv, y);
                    let r1 = self.b.select(a_nan, y, best);
                    let r2 = self.b.select(b_nan, fv, r1);
                    return Ok(Some(V::Scalar(r2)));
                }
                if values.len() == 3 && name == "clamp" && values[1].1 == f_ty && values[2].1 == f_ty && ret_ty == f_ty {
                    let lo = self.scalar(values[1].0, f_ty)?;
                    let hi = self.scalar(values[2].0, f_ty)?;
                    let lt_lo = self.b.fcmp(FloatCC::Olt, fv, lo);
                    let x1 = self.b.select(lt_lo, lo, fv);
                    let gt_hi = self.b.fcmp(FloatCC::Ogt, x1, hi);
                    let x2 = self.b.select(gt_hi, hi, x1);
                    return Ok(Some(V::Scalar(x2)));
                }
                if values.len() == 2
                    && name == "total_cmp"
                    && self.world.tys.kind(values[1].1).is_ref()
                    && self.world.tys.inner(values[1].1) == f_ty
                    && let Some(ord_def) = self.world.path_def("core::cmp::Ordering")
                    && let (Some(less_v), Some(equal_v), Some(greater_v)) = (
                        self.adt_variant_by_name(ord_def, "Less"),
                        self.adt_variant_by_name(ord_def, "Equal"),
                        self.adt_variant_by_name(ord_def, "Greater"),
                    )
                {
                    let rp = self.scalar(values[1].0, values[1].1)?;
                    let rv = self.b.load(ir_f, MemFlags::aligned(if is_f32 { 4 } else { 8 }), rp, 0);
                    let lb = self.b.cast(CastOp::Bitcast, ir_i, fv);
                    let rb = self.b.cast(CastOp::Bitcast, ir_i, rv);
                    let sh_sign = self.b.iconst(ir_i, if is_f32 { 31 } else { 63 });
                    let one = self.b.iconst(ir_i, 1);
                    let ls = self.b.binary(BinaryOp::Sshr, lb, sh_sign);
                    let rs = self.b.binary(BinaryOp::Sshr, rb, sh_sign);
                    let lmask = self.b.binary(BinaryOp::Ushr, ls, one);
                    let rmask = self.b.binary(BinaryOp::Ushr, rs, one);
                    let lk_v = self.b.binary(BinaryOp::Bxor, lb, lmask);
                    let rk_v = self.b.binary(BinaryOp::Bxor, rb, rmask);
                    let is_lt = self.b.icmp(IntCC::Slt, lk_v, rk_v);
                    let is_gt = self.b.icmp(IntCC::Sgt, lk_v, rk_v);
                    let less = self.construct(ret_ty, less_v, &[])?;
                    let equal = self.construct(ret_ty, equal_v, &[])?;
                    let greater = self.construct(ret_ty, greater_v, &[])?;
                    let lv = self.scalar(less, ret_ty)?;
                    let ev = self.scalar(equal, ret_ty)?;
                    let gv = self.scalar(greater, ret_ty)?;
                    let ge = self.b.select(is_gt, gv, ev);
                    let out = self.b.select(is_lt, lv, ge);
                    return Ok(Some(V::Scalar(out)));
                }
            }
        }
        if matches!(name.as_str(), "is_lt" | "is_le" | "is_gt" | "is_ge" | "is_eq" | "is_ne")
            && values.len() == 1
            && ret_ty == Tys::BOOL
            && self
                .world
                .tys
                .kind(if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty })
                == K::Adt
            && self
                .world
                .path_small(self.world.tys.a(if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty }))
                == "core::cmp::Ordering"
        {
            let ord_ty = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            let ord_def = self.world.tys.a(ord_ty);
            if let (Some(less_v), Some(equal_v), Some(greater_v)) = (
                self.adt_variant_by_name(ord_def, "Less"),
                self.adt_variant_by_name(ord_def, "Equal"),
                self.adt_variant_by_name(ord_def, "Greater"),
            ) {
                let raw = if rk.is_ref() {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    let v = self.read(Place::Mem(p, None), ord_ty)?;
                    self.scalar(v, ord_ty)?
                } else {
                    self.scalar(values[0].0, ord_ty)?
                };
                let lv = self.construct(ord_ty, less_v, &[])?;
                let ev = self.construct(ord_ty, equal_v, &[])?;
                let gv = self.construct(ord_ty, greater_v, &[])?;
                let ls = self.scalar(lv, ord_ty)?;
                let es = self.scalar(ev, ord_ty)?;
                let gs = self.scalar(gv, ord_ty)?;
                let out = match name.as_str() {
                    "is_lt" => self.b.icmp(IntCC::Eq, raw, ls),
                    "is_le" => self.b.icmp(IntCC::Ne, raw, gs),
                    "is_gt" => self.b.icmp(IntCC::Eq, raw, gs),
                    "is_ge" => self.b.icmp(IntCC::Ne, raw, ls),
                    "is_eq" => self.b.icmp(IntCC::Eq, raw, es),
                    _ => self.b.icmp(IntCC::Ne, raw, es),
                };
                return Ok(Some(V::Scalar(out)));
            }
        }
        if name == "then"
            && values.len() == 2
            && !rk.is_ref()
            && self.world.tys.kind(recv_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(recv_ty)) == "core::cmp::Ordering"
            && values[1].1 == recv_ty
            && ret_ty == recv_ty
            && let Some(eq_v) = self.adt_variant_by_name(self.world.tys.a(recv_ty), "Equal")
        {
            let a = self.scalar(values[0].0, recv_ty)?;
            let b = self.scalar(values[1].0, recv_ty)?;
            let eq = self.construct(recv_ty, eq_v, &[])?;
            let eq_s = self.scalar(eq, recv_ty)?;
            let is_eq = self.b.icmp(IntCC::Eq, a, eq_s);
            return Ok(Some(V::Scalar(self.b.select(is_eq, b, a))));
        }
        if name == "is_ascii_graphic" && values.len() == 1 && ret_ty == Tys::BOOL {
            let inner = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            if matches!(inner, Tys::U8 | Tys::CHAR) {
                let raw = if rk.is_ref() {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    let t = if inner == Tys::U8 { Type::I8 } else { Type::I32 };
                    self.b.load(t, MemFlags::aligned(t.bytes()), p, 0)
                } else {
                    self.scalar(values[0].0, recv_ty)?
                };
                let c = if inner == Tys::U8 {
                    self.b.cast(CastOp::Zext, Type::I32, raw)
                } else {
                    raw
                };
                let lo = self.b.iconst(Type::I32, 0x21);
                let hi = self.b.iconst(Type::I32, 0x7e);
                let g = self.b.icmp(IntCC::Uge, c, lo);
                let l = self.b.icmp(IntCC::Ule, c, hi);
                return Ok(Some(V::Scalar(self.b.binary(BinaryOp::Band, g, l))));
            }
        }
        if name == "is_digit" && values.len() == 2 && values[1].1 == Tys::U32 && ret_ty == Tys::BOOL {
            let inner = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            if inner == Tys::CHAR {
                let c = if rk.is_ref() {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    self.b.load(Type::I32, MemFlags::aligned(4), p, 0)
                } else {
                    self.scalar(values[0].0, recv_ty)?
                };
                let radix = self.scalar(values[1].0, Tys::U32)?;
                let d0 = self.b.iconst(Type::I32, b'0' as u128);
                let d9 = self.b.iconst(Type::I32, b'9' as u128);
                let la = self.b.iconst(Type::I32, b'a' as u128);
                let lz = self.b.iconst(Type::I32, b'z' as u128);
                let ua = self.b.iconst(Type::I32, b'A' as u128);
                let uz = self.b.iconst(Type::I32, b'Z' as u128);
                let ten = self.b.iconst(Type::I32, 10);
                let bad = self.b.iconst(Type::I32, 99);
                let gd = self.b.icmp(IntCC::Uge, c, d0);
                let ld = self.b.icmp(IntCC::Ule, c, d9);
                let is_d = self.b.binary(BinaryOp::Band, gd, ld);
                let gl = self.b.icmp(IntCC::Uge, c, la);
                let ll = self.b.icmp(IntCC::Ule, c, lz);
                let is_l = self.b.binary(BinaryOp::Band, gl, ll);
                let gu = self.b.icmp(IntCC::Uge, c, ua);
                let lu = self.b.icmp(IntCC::Ule, c, uz);
                let is_u = self.b.binary(BinaryOp::Band, gu, lu);
                let vd = self.b.binary(BinaryOp::Isub, c, d0);
                let dl = self.b.binary(BinaryOp::Isub, c, la);
                let vl = self.b.binary(BinaryOp::Iadd, dl, ten);
                let du = self.b.binary(BinaryOp::Isub, c, ua);
                let vu = self.b.binary(BinaryOp::Iadd, du, ten);
                let val = self.b.select(is_u, vu, bad);
                let val = self.b.select(is_l, vl, val);
                let val = self.b.select(is_d, vd, val);
                return Ok(Some(V::Scalar(self.b.icmp(IntCC::Ult, val, radix))));
            }
        }
        if name == "encode_utf8"
            && values.len() == 2
            && self.world.tys.kind(values[1].1).is_ref()
            && self.world.tys.kind(ret_ty).is_ref()
            && self.world.tys.inner(ret_ty) == Tys::STR
        {
            let inner = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            if inner == Tys::CHAR {
                let c = if rk.is_ref() {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    self.b.load(Type::I32, MemFlags::aligned(4), p, 0)
                } else {
                    self.scalar(values[0].0, recv_ty)?
                };
                let (dst, _) = self.pair(values[1].0, values[1].1)?;
                let len_var = self.b.declare_var(Type::I64);
                let c80 = self.b.iconst(Type::I32, 0x80);
                let c800 = self.b.iconst(Type::I32, 0x800);
                let c10000 = self.b.iconst(Type::I32, 0x10000);
                let b1 = self.b.create_block();
                let b2c = self.b.create_block();
                let b2 = self.b.create_block();
                let b3c = self.b.create_block();
                let b3 = self.b.create_block();
                let b4 = self.b.create_block();
                let done = self.b.create_block();
                let lt1 = self.b.icmp(IntCC::Ult, c, c80);
                self.b.brif(lt1, b1, &[], b2c, &[]);
                self.b.switch_to_block(b1);
                let ch0 = self.b.cast(CastOp::Trunc, Type::I8, c);
                self.b.store(MemFlags::aligned(1), ch0, dst, 0);
                let l1 = self.b.iconst(Type::I64, 1);
                self.b.def_var(len_var, l1);
                self.b.jump(done, &[]);
                self.b.switch_to_block(b2c);
                let lt2 = self.b.icmp(IntCC::Ult, c, c800);
                self.b.brif(lt2, b2, &[], b3c, &[]);
                self.b.switch_to_block(b2);
                let s6 = self.b.iconst(Type::I32, 6);
                let m3f = self.b.iconst(Type::I32, 0x3f);
                let t2 = self.b.iconst(Type::I32, 0xc0);
                let tc = self.b.iconst(Type::I32, 0x80);
                let hi2 = self.b.binary(BinaryOp::Ushr, c, s6);
                let w0 = self.b.binary(BinaryOp::Bor, hi2, t2);
                let lo2 = self.b.binary(BinaryOp::Band, c, m3f);
                let w1 = self.b.binary(BinaryOp::Bor, lo2, tc);
                let w0b = self.b.cast(CastOp::Trunc, Type::I8, w0);
                let w1b = self.b.cast(CastOp::Trunc, Type::I8, w1);
                self.b.store(MemFlags::aligned(1), w0b, dst, 0);
                self.b.store(MemFlags::aligned(1), w1b, dst, 1);
                let l2 = self.b.iconst(Type::I64, 2);
                self.b.def_var(len_var, l2);
                self.b.jump(done, &[]);
                self.b.switch_to_block(b3c);
                let lt3 = self.b.icmp(IntCC::Ult, c, c10000);
                self.b.brif(lt3, b3, &[], b4, &[]);
                self.b.switch_to_block(b3);
                let s12 = self.b.iconst(Type::I32, 12);
                let s6 = self.b.iconst(Type::I32, 6);
                let m3f = self.b.iconst(Type::I32, 0x3f);
                let t3 = self.b.iconst(Type::I32, 0xe0);
                let tc = self.b.iconst(Type::I32, 0x80);
                let x0 = self.b.binary(BinaryOp::Ushr, c, s12);
                let w0 = self.b.binary(BinaryOp::Bor, x0, t3);
                let x1 = self.b.binary(BinaryOp::Ushr, c, s6);
                let x1m = self.b.binary(BinaryOp::Band, x1, m3f);
                let w1 = self.b.binary(BinaryOp::Bor, x1m, tc);
                let x2m = self.b.binary(BinaryOp::Band, c, m3f);
                let w2 = self.b.binary(BinaryOp::Bor, x2m, tc);
                let w0b = self.b.cast(CastOp::Trunc, Type::I8, w0);
                let w1b = self.b.cast(CastOp::Trunc, Type::I8, w1);
                let w2b = self.b.cast(CastOp::Trunc, Type::I8, w2);
                self.b.store(MemFlags::aligned(1), w0b, dst, 0);
                self.b.store(MemFlags::aligned(1), w1b, dst, 1);
                self.b.store(MemFlags::aligned(1), w2b, dst, 2);
                let l3 = self.b.iconst(Type::I64, 3);
                self.b.def_var(len_var, l3);
                self.b.jump(done, &[]);
                self.b.switch_to_block(b4);
                let s18 = self.b.iconst(Type::I32, 18);
                let s12 = self.b.iconst(Type::I32, 12);
                let s6 = self.b.iconst(Type::I32, 6);
                let m3f = self.b.iconst(Type::I32, 0x3f);
                let t4 = self.b.iconst(Type::I32, 0xf0);
                let tc = self.b.iconst(Type::I32, 0x80);
                let x0 = self.b.binary(BinaryOp::Ushr, c, s18);
                let w0 = self.b.binary(BinaryOp::Bor, x0, t4);
                let x1 = self.b.binary(BinaryOp::Ushr, c, s12);
                let x1m = self.b.binary(BinaryOp::Band, x1, m3f);
                let w1 = self.b.binary(BinaryOp::Bor, x1m, tc);
                let x2 = self.b.binary(BinaryOp::Ushr, c, s6);
                let x2m = self.b.binary(BinaryOp::Band, x2, m3f);
                let w2 = self.b.binary(BinaryOp::Bor, x2m, tc);
                let x3m = self.b.binary(BinaryOp::Band, c, m3f);
                let w3 = self.b.binary(BinaryOp::Bor, x3m, tc);
                let w0b = self.b.cast(CastOp::Trunc, Type::I8, w0);
                let w1b = self.b.cast(CastOp::Trunc, Type::I8, w1);
                let w2b = self.b.cast(CastOp::Trunc, Type::I8, w2);
                let w3b = self.b.cast(CastOp::Trunc, Type::I8, w3);
                self.b.store(MemFlags::aligned(1), w0b, dst, 0);
                self.b.store(MemFlags::aligned(1), w1b, dst, 1);
                self.b.store(MemFlags::aligned(1), w2b, dst, 2);
                self.b.store(MemFlags::aligned(1), w3b, dst, 3);
                let l4 = self.b.iconst(Type::I64, 4);
                self.b.def_var(len_var, l4);
                self.b.jump(done, &[]);
                self.b.switch_to_block(done);
                let out_len = self.b.use_var(len_var);
                return Ok(Some(V::Pair(dst, out_len)));
            }
        }
        if name == "is_ascii_hexdigit" && values.len() == 1 && ret_ty == Tys::BOOL {
            let inner = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            if matches!(inner, Tys::U8 | Tys::CHAR) {
                let raw = if rk.is_ref() {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    let t = if inner == Tys::U8 { Type::I8 } else { Type::I32 };
                    self.b.load(t, MemFlags::aligned(t.bytes()), p, 0)
                } else {
                    self.scalar(values[0].0, recv_ty)?
                };
                let c = if inner == Tys::U8 {
                    self.b.cast(CastOp::Zext, Type::I32, raw)
                } else {
                    raw
                };
                let d0 = self.b.iconst(Type::I32, b'0' as u128);
                let d9 = self.b.iconst(Type::I32, b'9' as u128);
                let la = self.b.iconst(Type::I32, b'a' as u128);
                let lf = self.b.iconst(Type::I32, b'f' as u128);
                let ua = self.b.iconst(Type::I32, b'A' as u128);
                let uf = self.b.iconst(Type::I32, b'F' as u128);
                let g0 = self.b.icmp(IntCC::Uge, c, d0);
                let l0 = self.b.icmp(IntCC::Ule, c, d9);
                let c_dig = self.b.binary(BinaryOp::Band, g0, l0);
                let g1 = self.b.icmp(IntCC::Uge, c, la);
                let l1 = self.b.icmp(IntCC::Ule, c, lf);
                let c_lo = self.b.binary(BinaryOp::Band, g1, l1);
                let g2 = self.b.icmp(IntCC::Uge, c, ua);
                let l2 = self.b.icmp(IntCC::Ule, c, uf);
                let c_hi = self.b.binary(BinaryOp::Band, g2, l2);
                let lh = self.b.binary(BinaryOp::Bor, c_lo, c_hi);
                let h = self.b.binary(BinaryOp::Bor, c_dig, lh);
                return Ok(Some(V::Scalar(h)));
            }
        }
        if name == "len_utf8" && values.len() == 1 && ret_ty == Tys::USIZE {
            let inner = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            if inner == Tys::CHAR {
                let c = if rk.is_ref() {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    self.b.load(Type::I32, MemFlags::aligned(4), p, 0)
                } else {
                    self.scalar(values[0].0, recv_ty)?
                };
                let c1 = self.b.iconst(Type::I32, 0x80);
                let c2 = self.b.iconst(Type::I32, 0x800);
                let c3 = self.b.iconst(Type::I32, 0x10000);
                let v1 = self.b.iconst(Type::I64, 1);
                let v2 = self.b.iconst(Type::I64, 2);
                let v3 = self.b.iconst(Type::I64, 3);
                let v4 = self.b.iconst(Type::I64, 4);
                let k3 = self.b.icmp(IntCC::Ult, c, c3);
                let r = self.b.select(k3, v3, v4);
                let k2 = self.b.icmp(IntCC::Ult, c, c2);
                let r = self.b.select(k2, v2, r);
                let k1 = self.b.icmp(IntCC::Ult, c, c1);
                let r = self.b.select(k1, v1, r);
                return Ok(Some(V::Scalar(r)));
            }
        }
        if name == "is_whitespace" && values.len() == 1 && ret_ty == Tys::BOOL {
            let inner = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            if inner == Tys::CHAR {
                let c = if rk.is_ref() {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    self.b.load(Type::I32, MemFlags::aligned(4), p, 0)
                } else {
                    self.scalar(values[0].0, recv_ty)?
                };
                let sp = self.b.iconst(Type::I32, 0x20);
                let t0 = self.b.iconst(Type::I32, 0x09);
                let t1 = self.b.iconst(Type::I32, 0x0d);
                let is_sp = self.b.icmp(IntCC::Eq, c, sp);
                let gt0 = self.b.icmp(IntCC::Uge, c, t0);
                let lt1 = self.b.icmp(IntCC::Ule, c, t1);
                let is_t = self.b.binary(BinaryOp::Band, gt0, lt1);
                let ascii = self.b.binary(BinaryOp::Bor, is_sp, is_t);
                let nel = self.b.iconst(Type::I32, 0x85);
                let nbsp = self.b.iconst(Type::I32, 0xa0);
                let is_nel = self.b.icmp(IntCC::Eq, c, nel);
                let is_nbsp = self.b.icmp(IntCC::Eq, c, nbsp);
                let extra = self.b.binary(BinaryOp::Bor, is_nel, is_nbsp);
                let out = self.b.binary(BinaryOp::Bor, ascii, extra);
                return Ok(Some(V::Scalar(out)));
            }
        }
        if name == "to_digit"
            && values.len() == 2
            && values[1].1 == Tys::U32
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.tys.a(ret_ty) == opt_def
            && self.world.tys.args_of(ret_ty) == [Tys::U32]
            && let (Some(some_v), Some(none_v)) = (self.adt_variant_by_name(opt_def, "Some"), self.adt_variant_by_name(opt_def, "None"))
        {
            let inner = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            if inner == Tys::CHAR {
                let c = if rk.is_ref() {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    self.b.load(Type::I32, MemFlags::aligned(4), p, 0)
                } else {
                    self.scalar(values[0].0, recv_ty)?
                };
                let radix = self.scalar(values[1].0, Tys::U32)?;
                let d0 = self.b.iconst(Type::I32, b'0' as u128);
                let d9 = self.b.iconst(Type::I32, b'9' as u128);
                let la = self.b.iconst(Type::I32, b'a' as u128);
                let lz = self.b.iconst(Type::I32, b'z' as u128);
                let ua = self.b.iconst(Type::I32, b'A' as u128);
                let uz = self.b.iconst(Type::I32, b'Z' as u128);
                let ten = self.b.iconst(Type::I32, 10);
                let bad = self.b.iconst(Type::I32, 99);
                let gd = self.b.icmp(IntCC::Uge, c, d0);
                let ld = self.b.icmp(IntCC::Ule, c, d9);
                let is_d = self.b.binary(BinaryOp::Band, gd, ld);
                let gl = self.b.icmp(IntCC::Uge, c, la);
                let ll = self.b.icmp(IntCC::Ule, c, lz);
                let is_l = self.b.binary(BinaryOp::Band, gl, ll);
                let gu = self.b.icmp(IntCC::Uge, c, ua);
                let lu = self.b.icmp(IntCC::Ule, c, uz);
                let is_u = self.b.binary(BinaryOp::Band, gu, lu);
                let vd = self.b.binary(BinaryOp::Isub, c, d0);
                let dl = self.b.binary(BinaryOp::Isub, c, la);
                let vl = self.b.binary(BinaryOp::Iadd, dl, ten);
                let du = self.b.binary(BinaryOp::Isub, c, ua);
                let vu = self.b.binary(BinaryOp::Iadd, du, ten);
                let val = self.b.select(is_u, vu, bad);
                let val = self.b.select(is_l, vl, val);
                let val = self.b.select(is_d, vd, val);
                let ok = self.b.icmp(IntCC::Ult, val, radix);
                let dest = self.dest(ret_ty)?;
                let ok_bb = self.b.create_block();
                let no_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(ok, ok_bb, &[], no_bb, &[]);
                self.b.switch_to_block(ok_bb);
                let sv = self.construct(ret_ty, some_v, &[V::Scalar(val)])?;
                if let Some(d) = dest {
                    self.store(d, sv, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(no_bb);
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
        if matches!(name.as_str(), "to_ascii_lowercase" | "to_ascii_uppercase")
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.kind(ret_ty) == K::Adt
            && (self.world.prelude_def("String", true) == Some(self.world.tys.a(ret_ty))
                || (self.world.prelude_def("Vec", true) == Some(self.world.tys.a(ret_ty))
                    && self.world.tys.args_of(ret_ty).first().copied() == Some(Tys::U8)))
            && let Some((sp, sl, None)) = self.extract_as_bytes_arg(values[0], expr)?
            && let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(ret_ty)?
            && let Some(out) = self.alloc_vec_from_slice(sp, sl, ret_ty, expr)?
        {
            let to_upper = name == "to_ascii_uppercase";
            let op = self.spill(out, ret_ty)?;
            let oa = self.place_addr(op, ret_ty, expr)?;
            let dp = self.b.load(Type::Ptr, MemFlags::aligned(8), oa, ptr_off as i32);
            let dl = self.b.load(Type::I64, MemFlags::aligned(8), oa, len_off as i32);
            let zero = self.b.iconst(Type::I64, 0);
            let one = self.b.iconst(Type::I64, 1);
            let ua = self.b.iconst(Type::I8, if to_upper { b'a' as u128 } else { b'A' as u128 });
            let uz = self.b.iconst(Type::I8, if to_upper { b'z' as u128 } else { b'Z' as u128 });
            let bit = self.b.iconst(Type::I8, if to_upper { (!0x20u8) as u128 } else { 0x20 });
            let iv = self.b.declare_var(Type::I64);
            self.b.def_var(iv, zero);
            let hdr = self.b.create_block();
            let body = self.b.create_block();
            let done = self.b.create_block();
            self.b.jump(hdr, &[]);
            self.b.switch_to_block(hdr);
            let i = self.b.use_var(iv);
            let more = self.b.icmp(IntCC::Ult, i, dl);
            self.b.brif(more, body, &[], done, &[]);
            self.b.switch_to_block(body);
            let ip = self.b.cast(CastOp::Bitcast, Type::Ptr, i);
            let bp = self.b.binary(BinaryOp::Iadd, dp, ip);
            let b = self.b.load(Type::I8, MemFlags::aligned(1), bp, 0);
            let gu = self.b.icmp(IntCC::Uge, b, ua);
            let lu = self.b.icmp(IntCC::Ule, b, uz);
            let is_u = self.b.binary(BinaryOp::Band, gu, lu);
            let conv = if to_upper {
                self.b.binary(BinaryOp::Band, b, bit)
            } else {
                self.b.binary(BinaryOp::Bor, b, bit)
            };
            let nb = self.b.select(is_u, conv, b);
            self.b.store(MemFlags::aligned(1), nb, bp, 0);
            let next_i = self.b.binary(BinaryOp::Iadd, i, one);
            self.b.def_var(iv, next_i);
            self.b.jump(hdr, &[]);
            self.b.switch_to_block(done);
            return self.read(op, ret_ty).map(Some);
        }
        if matches!(name.as_str(), "to_ascii_lowercase" | "to_ascii_uppercase") && values.len() == 1 {
            let ct = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            if ct == Tys::U8 && ret_ty == Tys::U8 {
                let b = if rk.is_ref() {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    self.b.load(Type::I8, MemFlags::aligned(1), p, 0)
                } else {
                    self.scalar(values[0].0, Tys::U8)?
                };
                let to_upper = name == "to_ascii_uppercase";
                let lo = self.b.iconst(Type::I8, if to_upper { b'a' as u128 } else { b'A' as u128 });
                let hi = self.b.iconst(Type::I8, if to_upper { b'z' as u128 } else { b'Z' as u128 });
                let bit = self.b.iconst(Type::I8, if to_upper { (!0x20u8) as u128 } else { 0x20 });
                let ge = self.b.icmp(IntCC::Uge, b, lo);
                let le = self.b.icmp(IntCC::Ule, b, hi);
                let is_case = self.b.binary(BinaryOp::Band, ge, le);
                let conv = if to_upper {
                    self.b.binary(BinaryOp::Band, b, bit)
                } else {
                    self.b.binary(BinaryOp::Bor, b, bit)
                };
                return Ok(Some(V::Scalar(self.b.select(is_case, conv, b))));
            }
        }
        if matches!(name.as_str(), "make_ascii_lowercase" | "make_ascii_uppercase")
            && values.len() == 1
            && rk == K::RefMut
            && ret_ty == Tys::UNIT
        {
            let inner = self.world.tys.inner(recv_ty);
            let ik = self.world.tys.kind(inner);
            let to_upper = name == "make_ascii_uppercase";
            let ua = self.b.iconst(Type::I8, if to_upper { b'a' as u128 } else { b'A' as u128 });
            let uz = self.b.iconst(Type::I8, if to_upper { b'z' as u128 } else { b'Z' as u128 });
            let bit = self.b.iconst(Type::I8, if to_upper { (!0x20u8) as u128 } else { 0x20 });
            if inner == Tys::U8 {
                let p = self.scalar(values[0].0, recv_ty)?;
                let b = self.b.load(Type::I8, MemFlags::aligned(1), p, 0);
                let gu = self.b.icmp(IntCC::Uge, b, ua);
                let lu = self.b.icmp(IntCC::Ule, b, uz);
                let is_u = self.b.binary(BinaryOp::Band, gu, lu);
                let conv = if to_upper {
                    self.b.binary(BinaryOp::Band, b, bit)
                } else {
                    self.b.binary(BinaryOp::Bor, b, bit)
                };
                let nb = self.b.select(is_u, conv, b);
                self.b.store(MemFlags::aligned(1), nb, p, 0);
                return Ok(Some(V::Zst));
            }
            let pair_opt = if inner == Tys::STR || (ik == K::Slice && self.world.tys.inner(inner) == Tys::U8) {
                Some(self.pair(values[0].0, recv_ty)?)
            } else if ik == K::Adt
                && (self.world.prelude_def("String", true) == Some(self.world.tys.a(inner))
                    || (self.world.prelude_def("Vec", true) == Some(self.world.tys.a(inner))
                        && self.world.tys.args_of(inner).first().copied() == Some(Tys::U8)))
                && let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(inner)?
            {
                let oa = self.scalar(values[0].0, recv_ty)?;
                let dp = self.b.load(Type::Ptr, MemFlags::aligned(8), oa, ptr_off as i32);
                let dl = self.b.load(Type::I64, MemFlags::aligned(8), oa, len_off as i32);
                Some((dp, dl))
            } else {
                None
            };
            if let Some((dp, dl)) = pair_opt {
                let zero = self.b.iconst(Type::I64, 0);
                let one = self.b.iconst(Type::I64, 1);
                let iv = self.b.declare_var(Type::I64);
                self.b.def_var(iv, zero);
                let hdr = self.b.create_block();
                let body = self.b.create_block();
                let done = self.b.create_block();
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(hdr);
                let i = self.b.use_var(iv);
                let more = self.b.icmp(IntCC::Ult, i, dl);
                self.b.brif(more, body, &[], done, &[]);
                self.b.switch_to_block(body);
                let ip = self.b.cast(CastOp::Bitcast, Type::Ptr, i);
                let bp = self.b.binary(BinaryOp::Iadd, dp, ip);
                let b = self.b.load(Type::I8, MemFlags::aligned(1), bp, 0);
                let gu = self.b.icmp(IntCC::Uge, b, ua);
                let lu = self.b.icmp(IntCC::Ule, b, uz);
                let is_u = self.b.binary(BinaryOp::Band, gu, lu);
                let conv = if to_upper {
                    self.b.binary(BinaryOp::Band, b, bit)
                } else {
                    self.b.binary(BinaryOp::Bor, b, bit)
                };
                let nb = self.b.select(is_u, conv, b);
                self.b.store(MemFlags::aligned(1), nb, bp, 0);
                let next_i = self.b.binary(BinaryOp::Iadd, i, one);
                self.b.def_var(iv, next_i);
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(done);
                return Ok(Some(V::Zst));
            }
        }
        if name == "eq_ignore_ascii_case" && values.len() == 2 && ret_ty == Tys::BOOL {
            let lt = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            let rt = if self.world.tys.kind(values[1].1).is_ref() {
                self.world.tys.inner(values[1].1)
            } else {
                values[1].1
            };
            if lt == rt && matches!(lt, Tys::U8 | Tys::CHAR) {
                let it = if lt == Tys::U8 { Type::I8 } else { Type::I32 };
                let align = it.bytes();
                let a = if rk.is_ref() {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    self.b.load(it, MemFlags::aligned(align), p, 0)
                } else {
                    self.scalar(values[0].0, lt)?
                };
                let b = if self.world.tys.kind(values[1].1).is_ref() {
                    let p = self.scalar(values[1].0, values[1].1)?;
                    self.b.load(it, MemFlags::aligned(align), p, 0)
                } else {
                    self.scalar(values[1].0, rt)?
                };
                let ca = self.b.iconst(it, b'A' as u128);
                let cz = self.b.iconst(it, b'Z' as u128);
                let bit = self.b.iconst(it, 0x20);
                let a_ge = self.b.icmp(IntCC::Uge, a, ca);
                let a_le = self.b.icmp(IntCC::Ule, a, cz);
                let a_up = self.b.binary(BinaryOp::Band, a_ge, a_le);
                let a_or = self.b.binary(BinaryOp::Bor, a, bit);
                let a_lo = self.b.select(a_up, a_or, a);
                let b_ge = self.b.icmp(IntCC::Uge, b, ca);
                let b_le = self.b.icmp(IntCC::Ule, b, cz);
                let b_up = self.b.binary(BinaryOp::Band, b_ge, b_le);
                let b_or = self.b.binary(BinaryOp::Bor, b, bit);
                let b_lo = self.b.select(b_up, b_or, b);
                return Ok(Some(V::Scalar(self.b.icmp(IntCC::Eq, a_lo, b_lo))));
            }
        }
        if name == "eq_ignore_ascii_case"
            && values.len() == 2
            && rk.is_ref()
            && self.world.tys.kind(values[1].1).is_ref()
            && ret_ty == Tys::BOOL
            && let Some((lp, ll, None)) = self.extract_as_bytes_arg(values[0], expr)?
            && let Some((rp, rl, None)) = self.extract_as_bytes_arg(values[1], expr)?
        {
            let zero = self.b.iconst(Type::I64, 0);
            let one = self.b.iconst(Type::I64, 1);
            let ua = self.b.iconst(Type::I8, b'A' as u128);
            let uz = self.b.iconst(Type::I8, b'Z' as u128);
            let bit = self.b.iconst(Type::I8, 0x20);
            let res_v = self.b.declare_var(Type::I8);
            let z8 = self.b.iconst(Type::I8, 0);
            self.b.def_var(res_v, z8);
            let iv = self.b.declare_var(Type::I64);
            self.b.def_var(iv, zero);
            let hdr = self.b.create_block();
            let body = self.b.create_block();
            let eq_done = self.b.create_block();
            let done = self.b.create_block();
            let len_eq = self.b.icmp(IntCC::Eq, ll, rl);
            self.b.brif(len_eq, hdr, &[], done, &[]);
            self.b.switch_to_block(hdr);
            let i = self.b.use_var(iv);
            let more = self.b.icmp(IntCC::Ult, i, ll);
            self.b.brif(more, body, &[], eq_done, &[]);
            self.b.switch_to_block(body);
            let ip = self.b.cast(CastOp::Bitcast, Type::Ptr, i);
            let lpa = self.b.binary(BinaryOp::Iadd, lp, ip);
            let rpa = self.b.binary(BinaryOp::Iadd, rp, ip);
            let lb = self.b.load(Type::I8, MemFlags::aligned(1), lpa, 0);
            let rb = self.b.load(Type::I8, MemFlags::aligned(1), rpa, 0);
            let lgu = self.b.icmp(IntCC::Uge, lb, ua);
            let llu = self.b.icmp(IntCC::Ule, lb, uz);
            let lu = self.b.binary(BinaryOp::Band, lgu, llu);
            let rgu = self.b.icmp(IntCC::Uge, rb, ua);
            let rlu = self.b.icmp(IntCC::Ule, rb, uz);
            let ru = self.b.binary(BinaryOp::Band, rgu, rlu);
            let lb_lo = self.b.binary(BinaryOp::Bor, lb, bit);
            let rb_lo = self.b.binary(BinaryOp::Bor, rb, bit);
            let llb = self.b.select(lu, lb_lo, lb);
            let rrb = self.b.select(ru, rb_lo, rb);
            let next_i = self.b.binary(BinaryOp::Iadd, i, one);
            self.b.def_var(iv, next_i);
            let beq = self.b.icmp(IntCC::Eq, llb, rrb);
            self.b.brif(beq, hdr, &[], done, &[]);
            self.b.switch_to_block(eq_done);
            let o8 = self.b.iconst(Type::I8, 1);
            self.b.def_var(res_v, o8);
            self.b.jump(done, &[]);
            self.b.switch_to_block(done);
            return Ok(Some(V::Scalar(self.b.use_var(res_v))));
        }
        if name == "split_at_checked"
            && values.len() == 2
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && values[1].1 == Tys::USIZE
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.tys.a(ret_ty) == opt_def
            && let (Some(some_v), Some(none_v)) = (self.adt_variant_by_name(opt_def, "Some"), self.adt_variant_by_name(opt_def, "None"))
        {
            let tup_ty = self.world.tys.arg(ret_ty, 0);
            let (sp, sl) = self.pair(values[0].0, recv_ty)?;
            let mid = self.scalar(values[1].0, Tys::USIZE)?;
            let in_bounds = self.b.icmp(IntCC::Ule, mid, sl);
            let at_end = self.b.icmp(IntCC::Eq, mid, sl);
            let dest = self.dest(ret_ty)?;
            let chk_b = self.b.create_block();
            let ok_bb = self.b.create_block();
            let no_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(in_bounds, chk_b, &[], no_bb, &[]);
            self.b.switch_to_block(chk_b);
            let chk_c = self.b.create_block();
            self.b.brif(at_end, ok_bb, &[], chk_c, &[]);
            self.b.switch_to_block(chk_c);
            let mp = self.b.cast(CastOp::Bitcast, Type::Ptr, mid);
            let pmid = self.b.binary(BinaryOp::Iadd, sp, mp);
            let b = self.b.load(Type::I8, MemFlags::aligned(1), pmid, 0);
            let m = self.b.iconst(Type::I8, 0xc0);
            let cont = self.b.iconst(Type::I8, 0x80);
            let masked = self.b.binary(BinaryOp::Band, b, m);
            let is_bnd = self.b.icmp(IntCC::Ne, masked, cont);
            self.b.brif(is_bnd, ok_bb, &[], no_bb, &[]);
            self.b.switch_to_block(ok_bb);
            let mp2 = self.b.cast(CastOp::Bitcast, Type::Ptr, mid);
            let rp = self.b.binary(BinaryOp::Iadd, sp, mp2);
            let rl = self.b.binary(BinaryOp::Isub, sl, mid);
            let tup_lay = self.lay(tup_ty)?;
            let tslot = self.slot(tup_lay.size.max(1), tup_lay.align.max(1))?;
            let (tfl, tftys) = self.field_layout(tup_ty, NONE)?;
            let p0 = self.ptr_add(tslot, tfl.offsets[0]);
            self.store(Place::Mem(p0, None), V::Pair(sp, mid), tftys[0])?;
            let p1 = self.ptr_add(tslot, tfl.offsets[1]);
            self.store(Place::Mem(p1, None), V::Pair(rp, rl), tftys[1])?;
            let tv = self.read(Place::Mem(tslot, None), tup_ty)?;
            let sv = self.construct(ret_ty, some_v, &[tv])?;
            if let Some(d) = dest {
                self.store(d, sv, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(no_bb);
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
        if name == "into_inner"
            && values.len() == 1
            && rk == K::Adt
            && self
                .world
                .path_small(self.world.tys.a(recv_ty))
                .starts_with("core::sync::atomic::Atomic")
            && let Repr::Scalar(sc) = self.lay(ret_ty)?.repr
        {
            let ir_t = crate::lower::ir_scalar(sc);
            let p = self.spill(values[0].0, recv_ty)?;
            let a = self.place_addr(p, recv_ty, expr)?;
            let v = self.b.load(ir_t, MemFlags::aligned(ir_t.bytes()), a, 0);
            return Ok(Some(V::Scalar(v)));
        }
        if name == "checked_neg" && values.len() == 1 {
            let it_ty = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            let ik = self.world.tys.kind(it_ty);
            if ik.is_int()
                && let Some(opt_def) = self.world.prelude_def("Option", true)
                && self.world.tys.kind(ret_ty) == K::Adt
                && self.world.tys.a(ret_ty) == opt_def
                && self.world.tys.args_of(ret_ty) == [it_ty]
                && let (Some(some_v), Some(none_v)) = (self.adt_variant_by_name(opt_def, "Some"), self.adt_variant_by_name(opt_def, "None"))
                && let Repr::Scalar(sc) = self.lay(it_ty)?.repr
            {
                let ir_t = crate::lower::ir_scalar(sc);
                let bits = ir_t.bits() as u64;
                let a = if rk.is_ref() {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    self.b.load(ir_t, MemFlags::aligned(ir_t.bytes()), p, 0)
                } else {
                    self.scalar(values[0].0, recv_ty)?
                };
                let z = self.b.iconst(ir_t, 0);
                let ovf = if ik.is_signed() {
                    let min_v = self.b.iconst(ir_t, 1u128 << (bits - 1));
                    self.b.icmp(IntCC::Eq, a, min_v)
                } else {
                    self.b.icmp(IntCC::Ne, a, z)
                };
                let dest = self.dest(ret_ty)?;
                let ok_bb = self.b.create_block();
                let none_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(ovf, none_bb, &[], ok_bb, &[]);
                self.b.switch_to_block(ok_bb);
                let neg_a = self.b.binary(BinaryOp::Isub, z, a);
                let sv = self.construct(ret_ty, some_v, &[V::Scalar(neg_a)])?;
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
        if matches!(name.as_str(), "unsigned_abs" | "abs") && values.len() == 1 {
            let it_ty = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            let ik = self.world.tys.kind(it_ty);
            if ik.is_int()
                && ik.is_signed()
                && let Repr::Scalar(sc) = self.lay(it_ty)?.repr
            {
                let ir_t = crate::lower::ir_scalar(sc);
                let a = if rk.is_ref() {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    self.b.load(ir_t, MemFlags::aligned(ir_t.bytes()), p, 0)
                } else {
                    self.scalar(values[0].0, recv_ty)?
                };
                let z = self.b.iconst(ir_t, 0);
                let is_neg = self.b.icmp(IntCC::Slt, a, z);
                let neg_a = self.b.binary(BinaryOp::Isub, z, a);
                return Ok(Some(V::Scalar(self.b.select(is_neg, neg_a, a))));
            }
        }
        if matches!(name.as_str(), "floor_char_boundary" | "ceil_char_boundary")
            && values.len() == 2
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && values[1].1 == Tys::USIZE
            && ret_ty == Tys::USIZE
        {
            let (sp, sl) = self.pair(values[0].0, recv_ty)?;
            let idx = self.scalar(values[1].0, Tys::USIZE)?;
            let over = self.b.icmp(IntCC::Uge, idx, sl);
            let cur = self.b.declare_var(Type::I64);
            let clamped = self.b.select(over, sl, idx);
            self.b.def_var(cur, clamped);
            let hdr = self.b.create_block();
            let step = self.b.create_block();
            let done = self.b.create_block();
            let zero = self.b.iconst(Type::I64, 0);
            let one = self.b.iconst(Type::I64, 1);
            let mask = self.b.iconst(Type::I8, 0xc0);
            let cont = self.b.iconst(Type::I8, 0x80);
            self.b.brif(over, done, &[], hdr, &[]);
            self.b.switch_to_block(hdr);
            let i = self.b.use_var(cur);
            let in_mid = if name == "floor_char_boundary" {
                self.b.icmp(IntCC::Ugt, i, zero)
            } else {
                self.b.icmp(IntCC::Ult, i, sl)
            };
            self.b.brif(in_mid, step, &[], done, &[]);
            self.b.switch_to_block(step);
            let ip = self.b.cast(CastOp::Bitcast, Type::Ptr, i);
            let bp = self.b.binary(BinaryOp::Iadd, sp, ip);
            let b = self.b.load(Type::I8, MemFlags::aligned(1), bp, 0);
            let bm = self.b.binary(BinaryOp::Band, b, mask);
            let is_cont = self.b.icmp(IntCC::Eq, bm, cont);
            let next_i = if name == "floor_char_boundary" {
                self.b.binary(BinaryOp::Isub, i, one)
            } else {
                self.b.binary(BinaryOp::Iadd, i, one)
            };
            let upd = self.b.create_block();
            self.b.brif(is_cont, upd, &[], done, &[]);
            self.b.switch_to_block(upd);
            self.b.def_var(cur, next_i);
            self.b.jump(hdr, &[]);
            self.b.switch_to_block(done);
            return Ok(Some(V::Scalar(self.b.use_var(cur))));
        }
        if matches!(name.as_str(), "escape_debug" | "escape_default")
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.inner(recv_ty) == Tys::STR
            && self.world.tys.kind(ret_ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(ret_ty)).as_str(),
                "core::str::iter::EscapeDebug" | "core::str::iter::EscapeDefault"
            )
            && let Some((in_off, fm_ty)) = self.field_offset_by_name(ret_ty, "inner")?
            && let Some(fl) = self.flatten_iter_offsets(fm_ty)?
            && let Some(m) = self.map_iter_offsets(fl.outer_ty)?
            && let Some(ch) = self.chars_iter_offsets(m.iter_ty)?
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let (Some(some_v), Some(none_v)) = (self.adt_variant_by_name(opt_def, "Some"), self.adt_variant_by_name(opt_def, "None"))
        {
            let (sptr, slen) = self.pair(values[0].0, recv_ty)?;
            let len_p = self.b.cast(CastOp::Bitcast, Type::Ptr, slen);
            let end = self.b.binary(BinaryOp::Iadd, sptr, len_p);
            let ch_lay = self.lay(m.iter_ty)?;
            let ch_slot = self.slot(ch_lay.size.max(1), ch_lay.align.max(1))?;
            self.b.store(MemFlags::aligned(8), sptr, ch_slot, ch.ptr_off as i32);
            self.b.store(MemFlags::aligned(8), end, ch_slot, ch.end_off as i32);
            let ch_val = self.canonical_owned(ch_slot, m.iter_ty)?;
            let map_lay = self.lay(fl.outer_ty)?;
            let map_slot = self.slot(map_lay.size.max(1), map_lay.align.max(1))?;
            let mi_ptr = self.ptr_add(map_slot, m.iter_off);
            self.store(Place::Mem(mi_ptr, None), ch_val, m.iter_ty)?;
            let map_val = self.canonical_owned(map_slot, fl.outer_ty)?;
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            let fm_base = self.ptr_add(slot, in_off);
            let outer_opt = self.construct(fl.fuse_opt_ty, some_v, &[map_val])?;
            let none_front = self.construct(fl.inner_opt_ty, none_v, &[])?;
            let none_back = self.construct(fl.inner_opt_ty, none_v, &[])?;
            let op = self.ptr_add(fm_base, fl.iter_off);
            let fp = self.ptr_add(fm_base, fl.front_off);
            let bp = self.ptr_add(fm_base, fl.back_off);
            self.store(Place::Mem(op, None), outer_opt, fl.fuse_opt_ty)?;
            self.store(Place::Mem(fp, None), none_front, fl.inner_opt_ty)?;
            self.store(Place::Mem(bp, None), none_back, fl.inner_opt_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if matches!(name.as_str(), "swap_bytes" | "reverse_bits") && values.len() == 1 {
            let it_ty = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            let ik = self.world.tys.kind(it_ty);
            if ik.is_int()
                && ret_ty == it_ty
                && let Repr::Scalar(sc) = self.lay(it_ty)?.repr
            {
                let ir_t = crate::lower::ir_scalar(sc);
                let a = if rk.is_ref() {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    self.b.load(ir_t, MemFlags::aligned(ir_t.bytes()), p, 0)
                } else {
                    self.scalar(values[0].0, recv_ty)?
                };
                if name == "swap_bytes" {
                    let swapped = match ir_t {
                        Type::I8 => a,
                        Type::I16 => {
                            let z = self.b.cast(CastOp::Zext, Type::I32, a);
                            let s8 = self.b.iconst(Type::I32, 8);
                            let hi = self.b.binary(BinaryOp::Ishl, z, s8);
                            let lo = self.b.binary(BinaryOp::Ushr, z, s8);
                            let joined = self.b.binary(BinaryOp::Bor, hi, lo);
                            self.b.cast(CastOp::Trunc, Type::I16, joined)
                        }
                        Type::I32 | Type::I64 => self.b.unary(nanorust_ir::UnaryOp::Bswap, a),
                        Type::I128 => {
                            let s64 = self.b.iconst(Type::I128, 64);
                            let lo = self.b.cast(CastOp::Trunc, Type::I64, a);
                            let hi128 = self.b.binary(BinaryOp::Ushr, a, s64);
                            let hi = self.b.cast(CastOp::Trunc, Type::I64, hi128);
                            let lo_s = self.b.unary(nanorust_ir::UnaryOp::Bswap, lo);
                            let hi_s = self.b.unary(nanorust_ir::UnaryOp::Bswap, hi);
                            let lo_z = self.b.cast(CastOp::Zext, Type::I128, lo_s);
                            let hi_z = self.b.cast(CastOp::Zext, Type::I128, hi_s);
                            let lo_hi = self.b.binary(BinaryOp::Ishl, lo_z, s64);
                            self.b.binary(BinaryOp::Bor, lo_hi, hi_z)
                        }
                        _ => return Ok(None),
                    };
                    return Ok(Some(V::Scalar(swapped)));
                }
                let rev_word =
                    |b: &mut nanorust_ir::FunctionBuilder, t: Type, x: Value, m1: u128, m2: u128, m4: u128, do_bswap: bool| -> Value {
                        let c1 = b.iconst(t, 1);
                        let c2 = b.iconst(t, 2);
                        let c4 = b.iconst(t, 4);
                        let k1 = b.iconst(t, m1);
                        let k2 = b.iconst(t, m2);
                        let k4 = b.iconst(t, m4);
                        let t1a = b.binary(BinaryOp::Band, x, k1);
                        let a1 = b.binary(BinaryOp::Ishl, t1a, c1);
                        let t1b = b.binary(BinaryOp::Ushr, x, c1);
                        let b1 = b.binary(BinaryOp::Band, t1b, k1);
                        let x1 = b.binary(BinaryOp::Bor, a1, b1);
                        let t2a = b.binary(BinaryOp::Band, x1, k2);
                        let a2 = b.binary(BinaryOp::Ishl, t2a, c2);
                        let t2b = b.binary(BinaryOp::Ushr, x1, c2);
                        let b2 = b.binary(BinaryOp::Band, t2b, k2);
                        let x2 = b.binary(BinaryOp::Bor, a2, b2);
                        let t4a = b.binary(BinaryOp::Band, x2, k4);
                        let a4 = b.binary(BinaryOp::Ishl, t4a, c4);
                        let t4b = b.binary(BinaryOp::Ushr, x2, c4);
                        let b4 = b.binary(BinaryOp::Band, t4b, k4);
                        let x4 = b.binary(BinaryOp::Bor, a4, b4);
                        if do_bswap { b.unary(nanorust_ir::UnaryOp::Bswap, x4) } else { x4 }
                    };
                let reversed = match ir_t {
                    Type::I8 => {
                        let z = self.b.cast(CastOp::Zext, Type::I32, a);
                        let r = rev_word(&mut self.b, Type::I32, z, 0x55, 0x33, 0x0f, false);
                        self.b.cast(CastOp::Trunc, Type::I8, r)
                    }
                    Type::I16 => {
                        let z = self.b.cast(CastOp::Zext, Type::I32, a);
                        let r = rev_word(&mut self.b, Type::I32, z, 0x5555, 0x3333, 0x0f0f, false);
                        let s8 = self.b.iconst(Type::I32, 8);
                        let hi = self.b.binary(BinaryOp::Ishl, r, s8);
                        let lo = self.b.binary(BinaryOp::Ushr, r, s8);
                        let joined = self.b.binary(BinaryOp::Bor, hi, lo);
                        self.b.cast(CastOp::Trunc, Type::I16, joined)
                    }
                    Type::I32 => rev_word(&mut self.b, Type::I32, a, 0x5555_5555, 0x3333_3333, 0x0f0f_0f0f, true),
                    Type::I64 => rev_word(
                        &mut self.b,
                        Type::I64,
                        a,
                        0x5555_5555_5555_5555,
                        0x3333_3333_3333_3333,
                        0x0f0f_0f0f_0f0f_0f0f,
                        true,
                    ),
                    Type::I128 => {
                        let s64 = self.b.iconst(Type::I128, 64);
                        let lo = self.b.cast(CastOp::Trunc, Type::I64, a);
                        let hi128 = self.b.binary(BinaryOp::Ushr, a, s64);
                        let hi = self.b.cast(CastOp::Trunc, Type::I64, hi128);
                        let r_lo = rev_word(
                            &mut self.b,
                            Type::I64,
                            lo,
                            0x5555_5555_5555_5555,
                            0x3333_3333_3333_3333,
                            0x0f0f_0f0f_0f0f_0f0f,
                            true,
                        );
                        let r_hi = rev_word(
                            &mut self.b,
                            Type::I64,
                            hi,
                            0x5555_5555_5555_5555,
                            0x3333_3333_3333_3333,
                            0x0f0f_0f0f_0f0f_0f0f,
                            true,
                        );
                        let lo_z = self.b.cast(CastOp::Zext, Type::I128, r_lo);
                        let hi_z = self.b.cast(CastOp::Zext, Type::I128, r_hi);
                        let lo_hi = self.b.binary(BinaryOp::Ishl, lo_z, s64);
                        self.b.binary(BinaryOp::Bor, lo_hi, hi_z)
                    }
                    _ => return Ok(None),
                };
                return Ok(Some(V::Scalar(reversed)));
            }
        }
        if name == "checked_next_power_of_two" && values.len() == 1 {
            let it_ty = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            let ik = self.world.tys.kind(it_ty);
            if ik.is_int()
                && !ik.is_signed()
                && self.world.tys.kind(ret_ty) == K::Adt
                && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
                && self.world.tys.args_of(ret_ty) == [it_ty]
                && let Repr::Scalar(sc) = self.lay(it_ty)?.repr
                && let (Some(some_v), Some(none_v)) = (
                    self.adt_variant_by_name(self.world.tys.a(ret_ty), "Some"),
                    self.adt_variant_by_name(self.world.tys.a(ret_ty), "None"),
                )
            {
                let ir_t = crate::lower::ir_scalar(sc);
                let bits = ir_t.bits() as u64;
                let a = if rk.is_ref() {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    self.b.load(ir_t, MemFlags::aligned(ir_t.bytes()), p, 0)
                } else {
                    self.scalar(values[0].0, recv_ty)?
                };
                let max_p2 = self.b.iconst(ir_t, 1u128 << (bits - 1));
                let too_big = self.b.icmp(IntCC::Ugt, a, max_p2);
                let dest = self.dest(ret_ty)?;
                let none_bb = self.b.create_block();
                let ok_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(too_big, none_bb, &[], ok_bb, &[]);
                self.b.switch_to_block(ok_bb);
                let one = self.b.iconst(ir_t, 1);
                let le1 = self.b.icmp(IntCC::Ule, a, one);
                let m1 = self.b.binary(BinaryOp::Isub, a, one);
                let lz = self.b.unary(nanorust_ir::UnaryOp::Clz, m1);
                let bw = self.b.iconst(ir_t, bits as u128);
                let sh = self.b.binary(BinaryOp::Isub, bw, lz);
                let p2 = self.b.binary(BinaryOp::Ishl, one, sh);
                let res = self.b.select(le1, one, p2);
                let sv = self.construct(ret_ty, some_v, &[V::Scalar(res)])?;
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
        if name == "next_power_of_two" && values.len() == 1 {
            let it_ty = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            let ik = self.world.tys.kind(it_ty);
            if ik.is_int()
                && !ik.is_signed()
                && ret_ty == it_ty
                && let Repr::Scalar(sc) = self.lay(it_ty)?.repr
            {
                let ir_t = crate::lower::ir_scalar(sc);
                let bits = ir_t.bits() as u64;
                let a = if rk.is_ref() {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    self.b.load(ir_t, MemFlags::aligned(ir_t.bytes()), p, 0)
                } else {
                    self.scalar(values[0].0, recv_ty)?
                };
                let one = self.b.iconst(ir_t, 1);
                let le1 = self.b.icmp(IntCC::Ule, a, one);
                let m1 = self.b.binary(BinaryOp::Isub, a, one);
                let lz = self.b.unary(nanorust_ir::UnaryOp::Clz, m1);
                let bw = self.b.iconst(ir_t, bits as u128);
                let sh = self.b.binary(BinaryOp::Isub, bw, lz);
                let p2 = self.b.binary(BinaryOp::Ishl, one, sh);
                return Ok(Some(V::Scalar(self.b.select(le1, one, p2))));
            }
        }
        if matches!(
            name.as_str(),
            "rotate_left"
                | "rotate_right"
                | "checked_add"
                | "checked_sub"
                | "checked_mul"
                | "overflowing_add"
                | "overflowing_sub"
                | "overflowing_mul"
                | "checked_div"
                | "checked_rem"
                | "checked_shl"
                | "checked_shr"
                | "pow"
                | "wrapping_pow"
                | "wrapping_add_signed"
                | "rem_euclid"
                | "div_euclid"
                | "midpoint"
                | "saturating_mul"
                | "next_multiple_of"
                | "checked_next_multiple_of"
                | "abs_diff"
                | "wrapping_div"
                | "wrapping_rem"
                | "div_ceil"
                | "is_multiple_of"
        ) && values.len() == 2
        {
            let it_ty = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            let ik = self.world.tys.kind(it_ty);
            if ik.is_int()
                && let Repr::Scalar(sc) = self.lay(it_ty)?.repr
            {
                let ir_t = crate::lower::ir_scalar(sc);
                let bits = ir_t.bits() as u64;
                let a = if rk.is_ref() {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    self.b.load(ir_t, MemFlags::aligned(ir_t.bits() / 8), p, 0)
                } else {
                    self.scalar(values[0].0, recv_ty)?
                };
                if matches!(name.as_str(), "rotate_left" | "rotate_right") && values[1].1 == Tys::U32 && ret_ty == it_ty {
                    let n32 = self.scalar(values[1].0, Tys::U32)?;
                    let n = if ir_t == Type::I32 {
                        n32
                    } else if bits < 32 {
                        self.b.cast(CastOp::Trunc, ir_t, n32)
                    } else {
                        self.b.cast(CastOp::Zext, ir_t, n32)
                    };
                    let mask = self.b.iconst(ir_t, (bits - 1) as u128);
                    let s = self.b.binary(BinaryOp::Band, n, mask);
                    let bits_v = self.b.iconst(ir_t, bits as u128);
                    let inv_raw = self.b.binary(BinaryOp::Isub, bits_v, s);
                    let inv = self.b.binary(BinaryOp::Band, inv_raw, mask);
                    let (p1, p2) = if name == "rotate_left" {
                        (self.b.binary(BinaryOp::Ishl, a, s), self.b.binary(BinaryOp::Ushr, a, inv))
                    } else {
                        (self.b.binary(BinaryOp::Ushr, a, s), self.b.binary(BinaryOp::Ishl, a, inv))
                    };
                    return Ok(Some(V::Scalar(self.b.binary(BinaryOp::Bor, p1, p2))));
                }
                if name == "div_ceil" && !ik.is_signed() && values[1].1 == it_ty && ret_ty == it_ty {
                    let b = self.scalar(values[1].0, it_ty)?;
                    let q = self.b.binary(BinaryOp::Udiv, a, b);
                    let r = self.b.binary(BinaryOp::Urem, a, b);
                    let z = self.b.iconst(ir_t, 0);
                    let nz = self.b.icmp(IntCC::Ne, r, z);
                    let add1 = if ir_t == Type::I8 {
                        nz
                    } else {
                        self.b.cast(CastOp::Zext, ir_t, nz)
                    };
                    return Ok(Some(V::Scalar(self.b.binary(BinaryOp::Iadd, q, add1))));
                }
                if name == "is_multiple_of" && !ik.is_signed() && values[1].1 == it_ty && ret_ty == Tys::BOOL {
                    let b = self.scalar(values[1].0, it_ty)?;
                    let z = self.b.iconst(ir_t, 0);
                    let b_zero = self.b.icmp(IntCC::Eq, b, z);
                    let z_bb = self.b.create_block();
                    let nz_bb = self.b.create_block();
                    let join = self.b.create_block();
                    let res_var = self.b.declare_var(Type::I8);
                    self.b.brif(b_zero, z_bb, &[], nz_bb, &[]);
                    self.b.switch_to_block(z_bb);
                    let a_zero = self.b.icmp(IntCC::Eq, a, z);
                    self.b.def_var(res_var, a_zero);
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(nz_bb);
                    let rem = self.b.binary(BinaryOp::Urem, a, b);
                    let r_zero = self.b.icmp(IntCC::Eq, rem, z);
                    self.b.def_var(res_var, r_zero);
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(join);
                    return Ok(Some(V::Scalar(self.b.use_var(res_var))));
                }
                if matches!(name.as_str(), "overflowing_add" | "overflowing_sub" | "overflowing_mul")
                    && values[1].1 == it_ty
                    && self.world.tys.kind(ret_ty) == K::Tuple
                    && self.world.tys.args_of(ret_ty) == [it_ty, Tys::BOOL]
                {
                    let b = self.scalar(values[1].0, it_ty)?;
                    let z = self.b.iconst(ir_t, 0);
                    let (res_v, ovf) = if name == "overflowing_add" {
                        let s = self.b.binary(BinaryOp::Iadd, a, b);
                        let o = if ik.is_signed() {
                            let xa = self.b.binary(BinaryOp::Bxor, s, a);
                            let xb = self.b.binary(BinaryOp::Bxor, s, b);
                            let both = self.b.binary(BinaryOp::Band, xa, xb);
                            self.b.icmp(IntCC::Slt, both, z)
                        } else {
                            self.b.icmp(IntCC::Ult, s, a)
                        };
                        (s, o)
                    } else if name == "overflowing_sub" {
                        let d = self.b.binary(BinaryOp::Isub, a, b);
                        let o = if ik.is_signed() {
                            let xab = self.b.binary(BinaryOp::Bxor, a, b);
                            let xda = self.b.binary(BinaryOp::Bxor, d, a);
                            let both = self.b.binary(BinaryOp::Band, xab, xda);
                            self.b.icmp(IntCC::Slt, both, z)
                        } else {
                            self.b.icmp(IntCC::Ult, a, b)
                        };
                        (d, o)
                    } else {
                        let p = self.b.binary(BinaryOp::Imul, a, b);
                        let a_nz = self.b.icmp(IntCC::Ne, a, z);
                        let chk_bb = self.b.create_block();
                        let res_ovf = self.b.declare_var(Type::I8);
                        let zero8 = self.b.iconst(Type::I8, 0);
                        self.b.def_var(res_ovf, zero8);
                        let after_chk = self.b.create_block();
                        self.b.brif(a_nz, chk_bb, &[], after_chk, &[]);
                        self.b.switch_to_block(chk_bb);
                        let o_inner = if ik.is_signed() {
                            let neg1 = self.b.iconst(ir_t, if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 });
                            let min_val = self.b.iconst(ir_t, 1u128 << (bits - 1));
                            let is_n1 = self.b.icmp(IntCC::Eq, a, neg1);
                            let is_min = self.b.icmp(IntCC::Eq, b, min_val);
                            let spec = self.b.binary(BinaryOp::Band, is_n1, is_min);
                            let div_bb = self.b.create_block();
                            let spec_bb = self.b.create_block();
                            let m_join = self.b.create_block();
                            self.b.brif(spec, spec_bb, &[], div_bb, &[]);
                            self.b.switch_to_block(spec_bb);
                            let one8 = self.b.iconst(Type::I8, 1);
                            self.b.def_var(res_ovf, one8);
                            self.b.jump(m_join, &[]);
                            self.b.switch_to_block(div_bb);
                            let q = self.b.binary(BinaryOp::Sdiv, p, a);
                            let neq = self.b.icmp(IntCC::Ne, q, b);
                            self.b.def_var(res_ovf, neq);
                            self.b.jump(m_join, &[]);
                            self.b.switch_to_block(m_join);
                            self.b.use_var(res_ovf)
                        } else {
                            let q = self.b.binary(BinaryOp::Udiv, p, a);
                            self.b.icmp(IntCC::Ne, q, b)
                        };
                        self.b.def_var(res_ovf, o_inner);
                        self.b.jump(after_chk, &[]);
                        self.b.switch_to_block(after_chk);
                        (p, self.b.use_var(res_ovf))
                    };
                    let lay = self.lay(ret_ty)?;
                    let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
                    let p0 = self.ptr_add(slot, lay.offsets[0]);
                    self.store(Place::Mem(p0, None), V::Scalar(res_v), it_ty)?;
                    let p1 = self.ptr_add(slot, lay.offsets[1]);
                    self.store(Place::Mem(p1, None), V::Scalar(ovf), Tys::BOOL)?;
                    return self.canonical_owned(slot, ret_ty).map(Some);
                }
                if matches!(name.as_str(), "checked_add" | "checked_sub" | "checked_mul")
                    && values[1].1 == it_ty
                    && let Some(opt_def) = self.world.prelude_def("Option", true)
                    && self.world.tys.kind(ret_ty) == K::Adt
                    && self.world.tys.a(ret_ty) == opt_def
                    && self.world.tys.args_of(ret_ty) == [it_ty]
                    && let (Some(some_v), Some(none_v)) =
                        (self.adt_variant_by_name(opt_def, "Some"), self.adt_variant_by_name(opt_def, "None"))
                {
                    let b = self.scalar(values[1].0, it_ty)?;
                    let z = self.b.iconst(ir_t, 0);
                    let dest = self.dest(ret_ty)?;
                    let ok_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join = self.b.create_block();
                    let (res_v, ovf) = if name == "checked_add" {
                        let s = self.b.binary(BinaryOp::Iadd, a, b);
                        let o = if ik.is_signed() {
                            let xa = self.b.binary(BinaryOp::Bxor, s, a);
                            let xb = self.b.binary(BinaryOp::Bxor, s, b);
                            let both = self.b.binary(BinaryOp::Band, xa, xb);
                            self.b.icmp(IntCC::Slt, both, z)
                        } else {
                            self.b.icmp(IntCC::Ult, s, a)
                        };
                        (s, o)
                    } else if name == "checked_sub" {
                        let d = self.b.binary(BinaryOp::Isub, a, b);
                        let o = if ik.is_signed() {
                            let xab = self.b.binary(BinaryOp::Bxor, a, b);
                            let xda = self.b.binary(BinaryOp::Bxor, d, a);
                            let both = self.b.binary(BinaryOp::Band, xab, xda);
                            self.b.icmp(IntCC::Slt, both, z)
                        } else {
                            self.b.icmp(IntCC::Ult, a, b)
                        };
                        (d, o)
                    } else {
                        let p = self.b.binary(BinaryOp::Imul, a, b);
                        let a_nz = self.b.icmp(IntCC::Ne, a, z);
                        let chk_bb = self.b.create_block();
                        let res_ovf = self.b.declare_var(Type::I8);
                        let zero8 = self.b.iconst(Type::I8, 0);
                        self.b.def_var(res_ovf, zero8);
                        let after_chk = self.b.create_block();
                        self.b.brif(a_nz, chk_bb, &[], after_chk, &[]);
                        self.b.switch_to_block(chk_bb);
                        let o_inner = if ik.is_signed() {
                            let neg1 = self.b.iconst(ir_t, if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 });
                            let min_val = self.b.iconst(ir_t, 1u128 << (bits - 1));
                            let is_n1 = self.b.icmp(IntCC::Eq, a, neg1);
                            let is_min = self.b.icmp(IntCC::Eq, b, min_val);
                            let spec = self.b.binary(BinaryOp::Band, is_n1, is_min);
                            let div_bb = self.b.create_block();
                            let spec_bb = self.b.create_block();
                            let m_join = self.b.create_block();
                            self.b.brif(spec, spec_bb, &[], div_bb, &[]);
                            self.b.switch_to_block(spec_bb);
                            let one8 = self.b.iconst(Type::I8, 1);
                            self.b.def_var(res_ovf, one8);
                            self.b.jump(m_join, &[]);
                            self.b.switch_to_block(div_bb);
                            let q = self.b.binary(BinaryOp::Sdiv, p, a);
                            let neq = self.b.icmp(IntCC::Ne, q, b);
                            self.b.def_var(res_ovf, neq);
                            self.b.jump(m_join, &[]);
                            self.b.switch_to_block(m_join);
                            self.b.use_var(res_ovf)
                        } else {
                            let q = self.b.binary(BinaryOp::Udiv, p, a);
                            self.b.icmp(IntCC::Ne, q, b)
                        };
                        self.b.def_var(res_ovf, o_inner);
                        self.b.jump(after_chk, &[]);
                        self.b.switch_to_block(after_chk);
                        (p, self.b.use_var(res_ovf))
                    };
                    self.b.brif(ovf, none_bb, &[], ok_bb, &[]);
                    self.b.switch_to_block(ok_bb);
                    let sv = self.construct(ret_ty, some_v, &[V::Scalar(res_v)])?;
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
                if matches!(name.as_str(), "checked_shl" | "checked_shr")
                    && values[1].1 == Tys::U32
                    && let Some(opt_def) = self.world.prelude_def("Option", true)
                    && self.world.tys.kind(ret_ty) == K::Adt
                    && self.world.tys.a(ret_ty) == opt_def
                    && self.world.tys.args_of(ret_ty) == [it_ty]
                    && let (Some(some_v), Some(none_v)) =
                        (self.adt_variant_by_name(opt_def, "Some"), self.adt_variant_by_name(opt_def, "None"))
                {
                    let n32 = self.scalar(values[1].0, Tys::U32)?;
                    let lim = self.b.iconst(Type::I32, bits as u128);
                    let ok = self.b.icmp(IntCC::Ult, n32, lim);
                    let dest = self.dest(ret_ty)?;
                    let ok_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join = self.b.create_block();
                    self.b.brif(ok, ok_bb, &[], none_bb, &[]);
                    self.b.switch_to_block(ok_bb);
                    let n = if ir_t == Type::I32 {
                        n32
                    } else if bits < 32 {
                        self.b.cast(CastOp::Trunc, ir_t, n32)
                    } else {
                        self.b.cast(CastOp::Zext, ir_t, n32)
                    };
                    let op = if name == "checked_shl" {
                        BinaryOp::Ishl
                    } else if ik.is_signed() {
                        BinaryOp::Sshr
                    } else {
                        BinaryOp::Ushr
                    };
                    let shv = self.b.binary(op, a, n);
                    let sv = self.construct(ret_ty, some_v, &[V::Scalar(shv)])?;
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
                if name == "saturating_mul" && values[1].1 == it_ty && ret_ty == it_ty {
                    let b = self.scalar(values[1].0, it_ty)?;
                    let z = self.b.iconst(ir_t, 0);
                    let p = self.b.binary(BinaryOp::Imul, a, b);
                    let a_nz = self.b.icmp(IntCC::Ne, a, z);
                    let res_var = self.b.declare_var(ir_t);
                    self.b.def_var(res_var, p);
                    let chk_bb = self.b.create_block();
                    let done_bb = self.b.create_block();
                    self.b.brif(a_nz, chk_bb, &[], done_bb, &[]);
                    self.b.switch_to_block(chk_bb);
                    if ik.is_signed() {
                        let neg1 = self.b.iconst(ir_t, if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 });
                        let min_v = self.b.iconst(ir_t, 1u128 << (bits - 1));
                        let max_v = self.b.iconst(ir_t, (1u128 << (bits - 1)) - 1);
                        let is_n1 = self.b.icmp(IntCC::Eq, a, neg1);
                        let is_min = self.b.icmp(IntCC::Eq, b, min_v);
                        let spec = self.b.binary(BinaryOp::Band, is_n1, is_min);
                        let spec_bb = self.b.create_block();
                        let div_bb = self.b.create_block();
                        self.b.brif(spec, spec_bb, &[], div_bb, &[]);
                        self.b.switch_to_block(spec_bb);
                        self.b.def_var(res_var, max_v);
                        self.b.jump(done_bb, &[]);
                        self.b.switch_to_block(div_bb);
                        let q = self.b.binary(BinaryOp::Sdiv, p, a);
                        let ovf = self.b.icmp(IntCC::Ne, q, b);
                        let xab = self.b.binary(BinaryOp::Bxor, a, b);
                        let neg_res = self.b.icmp(IntCC::Slt, xab, z);
                        let sat = self.b.select(neg_res, min_v, max_v);
                        let sel = self.b.select(ovf, sat, p);
                        self.b.def_var(res_var, sel);
                        self.b.jump(done_bb, &[]);
                    } else {
                        let max_v = self.b.iconst(ir_t, if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 });
                        let q = self.b.binary(BinaryOp::Udiv, p, a);
                        let ovf = self.b.icmp(IntCC::Ne, q, b);
                        let sel = self.b.select(ovf, max_v, p);
                        self.b.def_var(res_var, sel);
                        self.b.jump(done_bb, &[]);
                    }
                    self.b.switch_to_block(done_bb);
                    return Ok(Some(V::Scalar(self.b.use_var(res_var))));
                }
                if name == "next_multiple_of" && !ik.is_signed() && values[1].1 == it_ty && ret_ty == it_ty {
                    let b = self.scalar(values[1].0, it_ty)?;
                    let z = self.b.iconst(ir_t, 0);
                    let r = self.b.binary(BinaryOp::Urem, a, b);
                    let is_z = self.b.icmp(IntCC::Eq, r, z);
                    let diff = self.b.binary(BinaryOp::Isub, b, r);
                    let bumped = self.b.binary(BinaryOp::Iadd, a, diff);
                    return Ok(Some(V::Scalar(self.b.select(is_z, a, bumped))));
                }
                if name == "abs_diff" && values[1].1 == it_ty {
                    let b = self.scalar(values[1].0, it_ty)?;
                    let cc = if ik.is_signed() { IntCC::Sge } else { IntCC::Uge };
                    let ge = self.b.icmp(cc, a, b);
                    let d1 = self.b.binary(BinaryOp::Isub, a, b);
                    let d2 = self.b.binary(BinaryOp::Isub, b, a);
                    return Ok(Some(V::Scalar(self.b.select(ge, d1, d2))));
                }
                if name == "wrapping_add_signed" && ret_ty == it_ty && self.world.tys.kind(values[1].1).is_int() {
                    let b = self.scalar(values[1].0, values[1].1)?;
                    return Ok(Some(V::Scalar(self.b.binary(BinaryOp::Iadd, a, b))));
                }
                if matches!(name.as_str(), "checked_div" | "checked_rem")
                    && values[1].1 == it_ty
                    && let Some(opt_def) = self.world.prelude_def("Option", true)
                    && self.world.tys.kind(ret_ty) == K::Adt
                    && self.world.tys.a(ret_ty) == opt_def
                    && self.world.tys.args_of(ret_ty) == [it_ty]
                    && let (Some(some_v), Some(none_v)) =
                        (self.adt_variant_by_name(opt_def, "Some"), self.adt_variant_by_name(opt_def, "None"))
                {
                    let b = self.scalar(values[1].0, it_ty)?;
                    let z = self.b.iconst(ir_t, 0);
                    let is_z = self.b.icmp(IntCC::Eq, b, z);
                    let ovf = if ik.is_signed() {
                        let neg1 = self.b.iconst(ir_t, if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 });
                        let min_v = self.b.iconst(ir_t, 1u128 << (bits - 1));
                        let eq_min = self.b.icmp(IntCC::Eq, a, min_v);
                        let eq_n1 = self.b.icmp(IntCC::Eq, b, neg1);
                        let spec = self.b.binary(BinaryOp::Band, eq_min, eq_n1);
                        self.b.binary(BinaryOp::Bor, is_z, spec)
                    } else {
                        is_z
                    };
                    let dest = self.dest(ret_ty)?;
                    let ok_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join = self.b.create_block();
                    self.b.brif(ovf, none_bb, &[], ok_bb, &[]);
                    self.b.switch_to_block(ok_bb);
                    let q = self.b.binary(
                        if name == "checked_div" {
                            if ik.is_signed() { BinaryOp::Sdiv } else { BinaryOp::Udiv }
                        } else if ik.is_signed() {
                            BinaryOp::Srem
                        } else {
                            BinaryOp::Urem
                        },
                        a,
                        b,
                    );
                    let sv = self.construct(ret_ty, some_v, &[V::Scalar(q)])?;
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
                if matches!(name.as_str(), "pow" | "wrapping_pow") && values[1].1 == Tys::U32 && ret_ty == it_ty {
                    let exp = self.scalar(values[1].0, Tys::U32)?;
                    let acc_v = self.b.declare_var(ir_t);
                    let base_v = self.b.declare_var(ir_t);
                    let exp_v = self.b.declare_var(Type::I32);
                    let one_i = self.b.iconst(ir_t, 1);
                    self.b.def_var(acc_v, one_i);
                    self.b.def_var(base_v, a);
                    self.b.def_var(exp_v, exp);
                    let hdr = self.b.create_block();
                    let body = self.b.create_block();
                    let done = self.b.create_block();
                    let z32 = self.b.iconst(Type::I32, 0);
                    let o32 = self.b.iconst(Type::I32, 1);
                    self.b.jump(hdr, &[]);
                    self.b.switch_to_block(hdr);
                    let e = self.b.use_var(exp_v);
                    let more = self.b.icmp(IntCC::Ne, e, z32);
                    self.b.brif(more, body, &[], done, &[]);
                    self.b.switch_to_block(body);
                    let bit = self.b.binary(BinaryOp::Band, e, o32);
                    let odd = self.b.icmp(IntCC::Ne, bit, z32);
                    let cur_acc = self.b.use_var(acc_v);
                    let cur_base = self.b.use_var(base_v);
                    let prod = self.b.binary(BinaryOp::Imul, cur_acc, cur_base);
                    let next_acc = self.b.select(odd, prod, cur_acc);
                    self.b.def_var(acc_v, next_acc);
                    let next_base = self.b.binary(BinaryOp::Imul, cur_base, cur_base);
                    self.b.def_var(base_v, next_base);
                    let next_e = self.b.binary(BinaryOp::Ushr, e, o32);
                    self.b.def_var(exp_v, next_e);
                    self.b.jump(hdr, &[]);
                    self.b.switch_to_block(done);
                    return Ok(Some(V::Scalar(self.b.use_var(acc_v))));
                }
                if name == "rem_euclid" && values[1].1 == it_ty && ret_ty == it_ty {
                    let b = self.scalar(values[1].0, it_ty)?;
                    if !ik.is_signed() {
                        return Ok(Some(V::Scalar(self.b.binary(BinaryOp::Urem, a, b))));
                    }
                    let z = self.b.iconst(ir_t, 0);
                    let r = self.b.binary(BinaryOp::Srem, a, b);
                    let r_neg = self.b.icmp(IntCC::Slt, r, z);
                    let b_neg = self.b.icmp(IntCC::Slt, b, z);
                    let abs_b = self.b.binary(BinaryOp::Isub, z, b);
                    let pos_b = self.b.select(b_neg, abs_b, b);
                    let fixed = self.b.binary(BinaryOp::Iadd, r, pos_b);
                    return Ok(Some(V::Scalar(self.b.select(r_neg, fixed, r))));
                }
                if name == "div_euclid" && values[1].1 == it_ty && ret_ty == it_ty {
                    let b = self.scalar(values[1].0, it_ty)?;
                    if !ik.is_signed() {
                        return Ok(Some(V::Scalar(self.b.binary(BinaryOp::Udiv, a, b))));
                    }
                    let z = self.b.iconst(ir_t, 0);
                    let one = self.b.iconst(ir_t, 1);
                    let q = self.b.binary(BinaryOp::Sdiv, a, b);
                    let r = self.b.binary(BinaryOp::Srem, a, b);
                    let r_neg = self.b.icmp(IntCC::Slt, r, z);
                    let b_pos = self.b.icmp(IntCC::Sgt, b, z);
                    let q_m1 = self.b.binary(BinaryOp::Isub, q, one);
                    let q_p1 = self.b.binary(BinaryOp::Iadd, q, one);
                    let adj = self.b.select(b_pos, q_m1, q_p1);
                    return Ok(Some(V::Scalar(self.b.select(r_neg, adj, q))));
                }
                if name == "midpoint" && values[1].1 == it_ty && ret_ty == it_ty {
                    let b = self.scalar(values[1].0, it_ty)?;
                    let one = self.b.iconst(ir_t, 1);
                    let band = self.b.binary(BinaryOp::Band, a, b);
                    let bxor = self.b.binary(BinaryOp::Bxor, a, b);
                    if !ik.is_signed() {
                        let half = self.b.binary(BinaryOp::Ushr, bxor, one);
                        return Ok(Some(V::Scalar(self.b.binary(BinaryOp::Iadd, band, half))));
                    }
                    let z = self.b.iconst(ir_t, 0);
                    let half = self.b.binary(BinaryOp::Sshr, bxor, one);
                    let m = self.b.binary(BinaryOp::Iadd, band, half);
                    let m_neg = self.b.icmp(IntCC::Slt, m, z);
                    let bxor_bit = self.b.binary(BinaryOp::Band, bxor, one);
                    let odd = self.b.icmp(IntCC::Ne, bxor_bit, z);
                    let bump = self.b.binary(BinaryOp::Band, m_neg, odd);
                    let mp1 = self.b.binary(BinaryOp::Iadd, m, one);
                    return Ok(Some(V::Scalar(self.b.select(bump, mp1, m))));
                }
                if name == "checked_next_multiple_of"
                    && !ik.is_signed()
                    && values[1].1 == it_ty
                    && self.world.tys.kind(ret_ty) == K::Adt
                    && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
                    && self.world.tys.args_of(ret_ty) == [it_ty]
                    && let (Some(some_v), Some(none_v)) = (
                        self.adt_variant_by_name(self.world.tys.a(ret_ty), "Some"),
                        self.adt_variant_by_name(self.world.tys.a(ret_ty), "None"),
                    )
                {
                    let b = self.scalar(values[1].0, it_ty)?;
                    let z = self.b.iconst(ir_t, 0);
                    let is_z = self.b.icmp(IntCC::Eq, b, z);
                    let dest = self.dest(ret_ty)?;
                    let none_bb = self.b.create_block();
                    let div_bb = self.b.create_block();
                    let add_bb = self.b.create_block();
                    let some_bb = self.b.create_block();
                    let join = self.b.create_block();
                    let res_var = self.b.declare_var(ir_t);
                    self.b.brif(is_z, none_bb, &[], div_bb, &[]);
                    self.b.switch_to_block(div_bb);
                    let rem = self.b.binary(BinaryOp::Urem, a, b);
                    let rem_z = self.b.icmp(IntCC::Eq, rem, z);
                    self.b.def_var(res_var, a);
                    self.b.brif(rem_z, some_bb, &[], add_bb, &[]);
                    self.b.switch_to_block(add_bb);
                    let diff = self.b.binary(BinaryOp::Isub, b, rem);
                    let sum = self.b.binary(BinaryOp::Iadd, a, diff);
                    let ovf = self.b.icmp(IntCC::Ult, sum, a);
                    self.b.def_var(res_var, sum);
                    self.b.brif(ovf, none_bb, &[], some_bb, &[]);
                    self.b.switch_to_block(some_bb);
                    let rv = self.b.use_var(res_var);
                    let sv = self.construct(ret_ty, some_v, &[V::Scalar(rv)])?;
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
                if matches!(name.as_str(), "wrapping_div" | "wrapping_rem") && values[1].1 == it_ty && ret_ty == it_ty {
                    let b = self.scalar(values[1].0, it_ty)?;
                    if !ik.is_signed() {
                        let op = if name == "wrapping_div" { BinaryOp::Udiv } else { BinaryOp::Urem };
                        return Ok(Some(V::Scalar(self.b.binary(op, a, b))));
                    }
                    let neg1 = self.b.iconst(ir_t, if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 });
                    let min_v = self.b.iconst(ir_t, 1u128 << (bits - 1));
                    let eq_min = self.b.icmp(IntCC::Eq, a, min_v);
                    let eq_n1 = self.b.icmp(IntCC::Eq, b, neg1);
                    let spec = self.b.binary(BinaryOp::Band, eq_min, eq_n1);
                    let res_var = self.b.declare_var(ir_t);
                    let spec_bb = self.b.create_block();
                    let div_bb = self.b.create_block();
                    let join = self.b.create_block();
                    self.b.brif(spec, spec_bb, &[], div_bb, &[]);
                    self.b.switch_to_block(spec_bb);
                    let sv = if name == "wrapping_div" { min_v } else { self.b.iconst(ir_t, 0) };
                    self.b.def_var(res_var, sv);
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(div_bb);
                    let op = if name == "wrapping_div" { BinaryOp::Sdiv } else { BinaryOp::Srem };
                    let q = self.b.binary(op, a, b);
                    self.b.def_var(res_var, q);
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(join);
                    return Ok(Some(V::Scalar(self.b.use_var(res_var))));
                }
            }
        }
        if name == "is_char_boundary"
            && values.len() == 2
            && rk.is_ref()
            && values[1].1 == Tys::USIZE
            && ret_ty == Tys::BOOL
            && let Some((sp, sl, None)) = self.extract_as_bytes_arg(values[0], expr)?
        {
            let idx = self.scalar(values[1].0, Tys::USIZE)?;
            let zero64 = self.b.iconst(Type::I64, 0);
            let is_z = self.b.icmp(IntCC::Eq, idx, zero64);
            let is_end = self.b.icmp(IntCC::Eq, idx, sl);
            let fast = self.b.binary(BinaryOp::Bor, is_z, is_end);
            let out_var = self.b.declare_var(Type::I8);
            let one8 = self.b.iconst(Type::I8, 1);
            let zero8 = self.b.iconst(Type::I8, 0);
            let t_bb = self.b.create_block();
            let chk_bb = self.b.create_block();
            let rd_bb = self.b.create_block();
            let f_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(fast, t_bb, &[], chk_bb, &[]);
            self.b.switch_to_block(t_bb);
            self.b.def_var(out_var, one8);
            self.b.jump(join, &[]);
            self.b.switch_to_block(chk_bb);
            let in_b = self.b.icmp(IntCC::Ult, idx, sl);
            self.b.brif(in_b, rd_bb, &[], f_bb, &[]);
            self.b.switch_to_block(rd_bb);
            let idx_p = self.b.cast(CastOp::Bitcast, Type::Ptr, idx);
            let bp = self.b.binary(BinaryOp::Iadd, sp, idx_p);
            let byte = self.b.load(Type::I8, MemFlags::aligned(1), bp, 0);
            let neg64 = self.b.iconst(Type::I8, (-64i8) as u8 as u128);
            let ok = self.b.icmp(IntCC::Sge, byte, neg64);
            self.b.def_var(out_var, ok);
            self.b.jump(join, &[]);
            self.b.switch_to_block(f_bb);
            self.b.def_var(out_var, zero8);
            self.b.jump(join, &[]);
            self.b.switch_to_block(join);
            return Ok(Some(V::Scalar(self.b.use_var(out_var))));
        }
        if matches!(name.as_str(), "trim" | "trim_start" | "trim_end")
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.kind(ret_ty).is_ref()
            && self.world.tys.inner(ret_ty) == Tys::STR
            && let Some((sp, sl, None)) = self.extract_as_bytes_arg(values[0], expr)?
        {
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let s_var = self.b.declare_var(Type::I64);
            let e_var = self.b.declare_var(Type::I64);
            self.b.def_var(s_var, zero64);
            self.b.def_var(e_var, sl);
            let c_sp = self.b.iconst(Type::I8, b' ' as u128);
            let c_tab = self.b.iconst(Type::I8, 0x09);
            let c_nl = self.b.iconst(Type::I8, 0x0a);
            let c_cr = self.b.iconst(Type::I8, 0x0a);
            let c_vt = self.b.iconst(Type::I8, 0x0b);
            let c_ff = self.b.iconst(Type::I8, 0x0c);
            if matches!(name.as_str(), "trim" | "trim_start") {
                let hdr = self.b.create_block();
                let chk = self.b.create_block();
                let adv = self.b.create_block();
                let done = self.b.create_block();
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(hdr);
                let sv = self.b.use_var(s_var);
                let ev = self.b.use_var(e_var);
                let more = self.b.icmp(IntCC::Ult, sv, ev);
                self.b.brif(more, chk, &[], done, &[]);
                self.b.switch_to_block(chk);
                let svp = self.b.cast(CastOp::Bitcast, Type::Ptr, sv);
                let bp = self.b.binary(BinaryOp::Iadd, sp, svp);
                let b = self.b.load(Type::I8, MemFlags::aligned(1), bp, 0);
                let w1 = self.b.icmp(IntCC::Eq, b, c_sp);
                let w2 = self.b.icmp(IntCC::Eq, b, c_tab);
                let w3 = self.b.icmp(IntCC::Eq, b, c_nl);
                let w4 = self.b.icmp(IntCC::Eq, b, c_cr);
                let w5 = self.b.icmp(IntCC::Eq, b, c_vt);
                let w6 = self.b.icmp(IntCC::Eq, b, c_ff);
                let w12 = self.b.binary(BinaryOp::Bor, w1, w2);
                let w34 = self.b.binary(BinaryOp::Bor, w3, w4);
                let w56 = self.b.binary(BinaryOp::Bor, w5, w6);
                let w14 = self.b.binary(BinaryOp::Bor, w12, w34);
                let is_ws = self.b.binary(BinaryOp::Bor, w14, w56);
                self.b.brif(is_ws, adv, &[], done, &[]);
                self.b.switch_to_block(adv);
                let ns = self.b.binary(BinaryOp::Iadd, sv, one64);
                self.b.def_var(s_var, ns);
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(done);
            }
            if matches!(name.as_str(), "trim" | "trim_end") {
                let hdr = self.b.create_block();
                let chk = self.b.create_block();
                let adv = self.b.create_block();
                let done = self.b.create_block();
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(hdr);
                let sv = self.b.use_var(s_var);
                let ev = self.b.use_var(e_var);
                let more = self.b.icmp(IntCC::Ult, sv, ev);
                self.b.brif(more, chk, &[], done, &[]);
                self.b.switch_to_block(chk);
                let pe = self.b.binary(BinaryOp::Isub, ev, one64);
                let pep = self.b.cast(CastOp::Bitcast, Type::Ptr, pe);
                let bp = self.b.binary(BinaryOp::Iadd, sp, pep);
                let b = self.b.load(Type::I8, MemFlags::aligned(1), bp, 0);
                let w1 = self.b.icmp(IntCC::Eq, b, c_sp);
                let w2 = self.b.icmp(IntCC::Eq, b, c_tab);
                let w3 = self.b.icmp(IntCC::Eq, b, c_nl);
                let w4 = self.b.icmp(IntCC::Eq, b, c_cr);
                let w5 = self.b.icmp(IntCC::Eq, b, c_vt);
                let w6 = self.b.icmp(IntCC::Eq, b, c_ff);
                let w12 = self.b.binary(BinaryOp::Bor, w1, w2);
                let w34 = self.b.binary(BinaryOp::Bor, w3, w4);
                let w56 = self.b.binary(BinaryOp::Bor, w5, w6);
                let w14 = self.b.binary(BinaryOp::Bor, w12, w34);
                let is_ws = self.b.binary(BinaryOp::Bor, w14, w56);
                self.b.brif(is_ws, adv, &[], done, &[]);
                self.b.switch_to_block(adv);
                self.b.def_var(e_var, pe);
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(done);
            }
            let fs = self.b.use_var(s_var);
            let fe = self.b.use_var(e_var);
            let fsp = self.b.cast(CastOp::Bitcast, Type::Ptr, fs);
            let out_p = self.b.binary(BinaryOp::Iadd, sp, fsp);
            let out_l = self.b.binary(BinaryOp::Isub, fe, fs);
            return Ok(Some(V::Pair(out_p, out_l)));
        }
        if name == "repeat"
            && values.len() == 2
            && rk.is_ref()
            && values[1].1 == Tys::USIZE
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("String", true) == Some(self.world.tys.a(ret_ty))
            && let Some((sp, sl, None)) = self.extract_as_bytes_arg(values[0], expr)?
            && let Some((ptr_off, cap_off, len_off, _)) = self.vec_field_offsets(ret_ty)?
            && let Some(alloc_fn) = self.alloc_import("__rust_alloc")
        {
            let n = self.scalar(values[1].0, Tys::USIZE)?;
            let total = self.b.binary(BinaryOp::Imul, sl, n);
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let non_empty = self.b.icmp(IntCC::Ne, total, zero64);
            let alloc_bb = self.b.create_block();
            let empty_bb = self.b.create_block();
            let join = self.b.create_block();
            let buf_var = self.b.declare_var(Type::Ptr);
            self.b.brif(non_empty, alloc_bb, &[], empty_bb, &[]);
            self.b.switch_to_block(alloc_bb);
            let buf = self.b.call(alloc_fn, &[total, one64], &[Type::Ptr])[0];
            self.b.def_var(buf_var, buf);
            let idx_var = self.b.declare_var(Type::I64);
            self.b.def_var(idx_var, zero64);
            let lhdr = self.b.create_block();
            let lbody = self.b.create_block();
            self.b.jump(lhdr, &[]);
            self.b.switch_to_block(lhdr);
            let iv = self.b.use_var(idx_var);
            let more = self.b.icmp(IntCC::Ult, iv, n);
            self.b.brif(more, lbody, &[], join, &[]);
            self.b.switch_to_block(lbody);
            let off = self.b.binary(BinaryOp::Imul, iv, sl);
            let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
            let dst = self.b.binary(BinaryOp::Iadd, buf, off_p);
            self.b.memcpy(dst, sp, sl);
            let ni = self.b.binary(BinaryOp::Iadd, iv, one64);
            self.b.def_var(idx_var, ni);
            self.b.jump(lhdr, &[]);
            self.b.switch_to_block(empty_bb);
            let dangle = self.b.iconst(Type::Ptr, 1);
            self.b.def_var(buf_var, dangle);
            self.b.jump(join, &[]);
            self.b.switch_to_block(join);
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            let fbuf = self.b.use_var(buf_var);
            self.b.store(MemFlags::aligned(8), fbuf, slot, ptr_off as i32);
            self.b.store(MemFlags::aligned(8), total, slot, cap_off as i32);
            self.b.store(MemFlags::aligned(8), total, slot, len_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "as_path"
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "std::path::PathBuf"
            && self.world.tys.kind(ret_ty).is_ref()
            && let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(self.world.tys.inner(recv_ty))?
        {
            let addr = self.scalar(values[0].0, recv_ty)?;
            let ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, ptr_off as i32);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), addr, len_off as i32);
            return Ok(Some(V::Pair(ptr, len)));
        }
        if name == "as_os_str"
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "std::path::Path"
            && self.world.tys.kind(ret_ty).is_ref()
        {
            let (ptr, len) = self.pair(values[0].0, recv_ty)?;
            return Ok(Some(V::Pair(ptr, len)));
        }
        if name == "to_os_string"
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "std::ffi::os_str::OsString"
            && let Some((p, l, None)) = self.extract_as_bytes_arg(values[0], expr)?
            && let Some(out) = self.alloc_vec_from_slice(p, l, ret_ty, expr)?
        {
            return Ok(Some(out));
        }
        if name == "ancestors"
            && values.len() == 1
            && rk.is_ref()
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "std::path::Ancestors"
            && let Some((next_off, opt_ty)) = self.field_offset_by_name(ret_ty, "next")?
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
            && let Some((p, l, None)) = self.extract_as_bytes_arg(values[0], expr)?
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            let sv = self.construct(opt_ty, some_v, &[V::Pair(p, l)])?;
            let dst = self.ptr_add(slot, next_off);
            self.store(Place::Mem(dst, None), sv, opt_ty)?;
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "next"
            && values.len() == 1
            && rk == K::RefMut
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "std::path::Ancestors"
            && let Some((next_off, opt_ty)) = self.field_offset_by_name(self.world.tys.inner(recv_ty), "next")?
            && opt_ty == ret_ty
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
            && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
            && let Some(path_adt) = self.world.path_def("std::path::Path")
        {
            let path_adt_ty = self.world.tys.adt(path_adt, &[]);
            if let Some((parent_def, _)) = self.world.ext_methods(path_adt_ty, "parent", true).first().copied() {
                let anc_ptr = self.scalar(values[0].0, recv_ty)?;
                let opt_ptr = self.ptr_add(anc_ptr, next_off);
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
        if matches!(name.as_str(), "mul" | "div" | "saturating_mul")
            && values.len() == 2
            && rk == K::Adt
            && self.world.path_small(self.world.tys.a(recv_ty)) == "core::time::Duration"
            && values[1].1 == Tys::U32
            && ret_ty == recv_ty
            && let Some((secs_off, _)) = self.field_offset_by_name(recv_ty, "secs")?
            && let Some((nanos_off, _)) = self.field_offset_by_name(recv_ty, "nanos")?
        {
            let dp = self.spill(values[0].0, recv_ty)?;
            let da = self.place_addr(dp, recv_ty, expr)?;
            let secs = self.b.load(Type::I64, MemFlags::aligned(8), da, secs_off as i32);
            let nanos32 = self.b.load(Type::I32, MemFlags::aligned(4), da, nanos_off as i32);
            let nanos64 = self.b.cast(CastOp::Zext, Type::I64, nanos32);
            let rhs32 = self.scalar(values[1].0, Tys::U32)?;
            let rhs64 = self.b.cast(CastOp::Zext, Type::I64, rhs32);
            let bil = self.b.iconst(Type::I64, 1_000_000_000);
            let (out_secs, out_nanos32) = if name != "div" {
                let total_nanos = self.b.binary(BinaryOp::Imul, nanos64, rhs64);
                let extra_secs = self.b.binary(BinaryOp::Udiv, total_nanos, bil);
                let rem_nanos = self.b.binary(BinaryOp::Urem, total_nanos, bil);
                let nanos = self.b.cast(CastOp::Trunc, Type::I32, rem_nanos);
                if name == "saturating_mul" {
                    let (product, mul_overflow) = self.b.overflow(OverflowOp::Umul, secs, rhs64);
                    let (sum, add_overflow) = self.b.overflow(OverflowOp::Uadd, product, extra_secs);
                    let overflow = self.b.binary(BinaryOp::Bor, mul_overflow, add_overflow);
                    let max_secs = self.b.iconst(Type::I64, u64::MAX as u128);
                    let max_nanos = self.b.iconst(Type::I32, 999_999_999);
                    (self.b.select(overflow, max_secs, sum), self.b.select(overflow, max_nanos, nanos))
                } else {
                    let product = self.b.binary(BinaryOp::Imul, secs, rhs64);
                    (self.b.binary(BinaryOp::Iadd, product, extra_secs), nanos)
                }
            } else {
                let os = self.b.binary(BinaryOp::Udiv, secs, rhs64);
                let rem_s = self.b.binary(BinaryOp::Urem, secs, rhs64);
                let rem_ns = self.b.binary(BinaryOp::Imul, rem_s, bil);
                let tot_ns = self.b.binary(BinaryOp::Iadd, rem_ns, nanos64);
                let on64 = self.b.binary(BinaryOp::Udiv, tot_ns, rhs64);
                let on = self.b.cast(CastOp::Trunc, Type::I32, on64);
                (os, on)
            };
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            self.b.store(MemFlags::aligned(8), out_secs, slot, secs_off as i32);
            self.b.store(MemFlags::aligned(4), out_nanos32, slot, nanos_off as i32);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if name == "to_ascii_uppercase" && values.len() == 1 {
            let ct = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            let ck = self.world.tys.kind(ct);
            if matches!(ck, K::U8 | K::Char) && ret_ty == ct {
                let c32 = if rk.is_ref() {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    if ck == K::U8 {
                        let b = self.b.load(Type::I8, MemFlags::aligned(1), p, 0);
                        self.b.cast(CastOp::Zext, Type::I32, b)
                    } else {
                        self.b.load(Type::I32, MemFlags::aligned(4), p, 0)
                    }
                } else {
                    let v = self.scalar(values[0].0, recv_ty)?;
                    if ck == K::U8 { self.b.cast(CastOp::Zext, Type::I32, v) } else { v }
                };
                let ca = self.b.iconst(Type::I32, b'a' as u128);
                let cz = self.b.iconst(Type::I32, b'z' as u128);
                let l0 = self.b.icmp(IntCC::Uge, c32, ca);
                let l1 = self.b.icmp(IntCC::Ule, c32, cz);
                let is_lo = self.b.binary(BinaryOp::Band, l0, l1);
                let diff = self.b.iconst(Type::I32, 32);
                let up = self.b.binary(BinaryOp::Isub, c32, diff);
                let out32 = self.b.select(is_lo, up, c32);
                let out = if ck == K::U8 {
                    self.b.cast(CastOp::Trunc, Type::I8, out32)
                } else {
                    out32
                };
                return Ok(Some(V::Scalar(out)));
            }
        }
        if matches!(name.as_str(), "to_lowercase" | "to_uppercase")
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(ret_ty)).as_str(),
                "core::char::ToLowercase" | "core::char::ToUppercase"
            )
        {
            let ct = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            if ct == Tys::CHAR {
                let c32 = if rk.is_ref() {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    self.b.load(Type::I32, MemFlags::aligned(4), p, 0)
                } else {
                    self.scalar(values[0].0, recv_ty)?
                };
                let ret_adt = self.world.tys.a(ret_ty);
                self.world.load_adt(ret_adt);
                let (flay, ftys) = self.field_layout(ret_ty, NONE)?;
                let folded = if name == "to_lowercase" {
                    let c_a = self.b.iconst(Type::I32, b'A' as u128);
                    let c_z = self.b.iconst(Type::I32, b'Z' as u128);
                    let d32 = self.b.iconst(Type::I32, 32);
                    let ge_a = self.b.icmp(IntCC::Uge, c32, c_a);
                    let le_z = self.b.icmp(IntCC::Ule, c32, c_z);
                    let is_up = self.b.binary(BinaryOp::Band, ge_a, le_z);
                    let lc = self.b.binary(BinaryOp::Iadd, c32, d32);
                    self.b.select(is_up, lc, c32)
                } else {
                    let c_a = self.b.iconst(Type::I32, b'a' as u128);
                    let c_z = self.b.iconst(Type::I32, b'z' as u128);
                    let d32 = self.b.iconst(Type::I32, 32);
                    let ge_a = self.b.icmp(IntCC::Uge, c32, c_a);
                    let le_z = self.b.icmp(IntCC::Ule, c32, c_z);
                    let is_lo = self.b.binary(BinaryOp::Band, ge_a, le_z);
                    let uc = self.b.binary(BinaryOp::Isub, c32, d32);
                    self.b.select(is_lo, uc, c32)
                };
                if ftys.len() == 1 && self.world.tys.kind(ftys[0]) == K::Adt {
                    let cmi_ty = ftys[0];
                    let cmi_adt = self.world.tys.a(cmi_ty);
                    self.world.load_adt(cmi_adt);
                    if let Some(one_v) = self.adt_variant_by_name(cmi_adt, "One") {
                        let inner_v = self.construct(cmi_ty, one_v, &[V::Scalar(folded)])?;
                        let slot = self.slot(flay.size.max(1), flay.align.max(1))?;
                        let fa = self.ptr_add(slot, flay.offsets[0]);
                        self.store(Place::Mem(fa, None), inner_v, cmi_ty)?;
                        return self.canonical_owned(slot, ret_ty).map(Some);
                    }
                    let (cmi_flay, cmi_ftys) = self.field_layout(cmi_ty, NONE)?;
                    if cmi_ftys.len() == 1
                        && let Some(ai) = self.array_into_iter_offsets(cmi_ftys[0])?
                    {
                        let slot = self.slot(flay.size.max(1), flay.align.max(1))?;
                        let zero8 = self.b.iconst(Type::I8, 0);
                        let sz_v = self.b.iconst(Type::I64, flay.size.max(1) as u128);
                        self.b.memset(slot, zero8, sz_v);
                        let base_off = flay.offsets[0] + cmi_flay.offsets[0];
                        let z64 = self.b.iconst(Type::I64, 0);
                        let o64 = self.b.iconst(Type::I64, 1);
                        self.b.store(MemFlags::aligned(4), folded, slot, (base_off + ai.data_off) as i32);
                        self.b.store(MemFlags::aligned(8), z64, slot, (base_off + ai.start_off) as i32);
                        self.b.store(MemFlags::aligned(8), o64, slot, (base_off + ai.end_off) as i32);
                        return self.canonical_owned(slot, ret_ty).map(Some);
                    }
                }
            }
        }
        if name == "ilog2" && values.len() == 1 && ret_ty == Tys::U32 {
            let it_ty = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            let ik = self.world.tys.kind(it_ty);
            if ik.is_int()
                && let Repr::Scalar(sc) = self.lay(it_ty)?.repr
            {
                let ir_t = crate::lower::ir_scalar(sc);
                let bits = ir_t.bits();
                let a = if rk.is_ref() {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    self.b.load(ir_t, MemFlags::aligned(ir_t.bytes()), p, 0)
                } else {
                    self.scalar(values[0].0, recv_ty)?
                };
                let lz_raw = if ir_t == Type::I128 {
                    let sh64 = self.b.iconst(Type::I128, 64);
                    let hi128 = self.b.binary(BinaryOp::Ushr, a, sh64);
                    let hi = self.b.cast(CastOp::Trunc, Type::I64, hi128);
                    let lo = self.b.cast(CastOp::Trunc, Type::I64, a);
                    let z64 = self.b.iconst(Type::I64, 0);
                    let hi_z = self.b.icmp(IntCC::Eq, hi, z64);
                    let hi_clz = self.b.unary(nanorust_ir::UnaryOp::Clz, hi);
                    let hi_lz = self.b.cast(CastOp::Trunc, Type::I32, hi_clz);
                    let lo_clz = self.b.unary(nanorust_ir::UnaryOp::Clz, lo);
                    let lo_lz = self.b.cast(CastOp::Trunc, Type::I32, lo_clz);
                    let c64 = self.b.iconst(Type::I32, 64);
                    let lo_tot = self.b.binary(BinaryOp::Iadd, lo_lz, c64);
                    self.b.select(hi_z, lo_tot, hi_lz)
                } else {
                    let clz = self.b.unary(nanorust_ir::UnaryOp::Clz, a);
                    if bits < 32 {
                        self.b.cast(CastOp::Zext, Type::I32, clz)
                    } else if bits == 32 {
                        clz
                    } else {
                        self.b.cast(CastOp::Trunc, Type::I32, clz)
                    }
                };
                let max_b = self.b.iconst(Type::I32, (bits - 1) as u128);
                return Ok(Some(V::Scalar(self.b.binary(BinaryOp::Isub, max_b, lz_raw))));
            }
        }
        if matches!(
            name.as_str(),
            "is_ascii"
                | "is_ascii_alphanumeric"
                | "is_alphanumeric"
                | "is_alphabetic"
                | "is_ascii_alphabetic"
                | "is_ascii_lowercase"
                | "is_ascii_uppercase"
                | "is_ascii_digit"
                | "is_ascii_whitespace"
                | "is_ascii_punctuation"
                | "is_lowercase"
                | "is_uppercase"
                | "is_numeric"
        ) && values.len() == 1
            && ret_ty == Tys::BOOL
        {
            let ct = if rk.is_ref() { self.world.tys.inner(recv_ty) } else { recv_ty };
            let ck = self.world.tys.kind(ct);
            if matches!(ck, K::Char | K::U8) {
                let c32 = if rk.is_ref() {
                    let p = self.scalar(values[0].0, recv_ty)?;
                    if ck == K::U8 {
                        let b = self.b.load(Type::I8, MemFlags::aligned(1), p, 0);
                        self.b.cast(CastOp::Zext, Type::I32, b)
                    } else {
                        self.b.load(Type::I32, MemFlags::aligned(4), p, 0)
                    }
                } else {
                    let v = self.scalar(values[0].0, recv_ty)?;
                    if ck == K::U8 { self.b.cast(CastOp::Zext, Type::I32, v) } else { v }
                };
                if name == "is_ascii" {
                    let lim = self.b.iconst(Type::I32, 0x7f);
                    return Ok(Some(V::Scalar(self.b.icmp(IntCC::Ule, c32, lim))));
                }
                let c0 = self.b.iconst(Type::I32, b'0' as u128);
                let c9 = self.b.iconst(Type::I32, b'9' as u128);
                let ca = self.b.iconst(Type::I32, b'a' as u128);
                let cz = self.b.iconst(Type::I32, b'z' as u128);
                let c_a = self.b.iconst(Type::I32, b'A' as u128);
                let c_z = self.b.iconst(Type::I32, b'Z' as u128);
                let d0 = self.b.icmp(IntCC::Uge, c32, c0);
                let d1 = self.b.icmp(IntCC::Ule, c32, c9);
                let is_dig = self.b.binary(BinaryOp::Band, d0, d1);
                let l0 = self.b.icmp(IntCC::Uge, c32, ca);
                let l1 = self.b.icmp(IntCC::Ule, c32, cz);
                let is_lo = self.b.binary(BinaryOp::Band, l0, l1);
                let h0 = self.b.icmp(IntCC::Uge, c32, c_a);
                let h1 = self.b.icmp(IntCC::Ule, c32, c_z);
                let is_hi = self.b.binary(BinaryOp::Band, h0, h1);
                let is_alpha = self.b.binary(BinaryOp::Bor, is_lo, is_hi);
                if name == "is_ascii_lowercase" {
                    return Ok(Some(V::Scalar(is_lo)));
                }
                if name == "is_ascii_uppercase" {
                    return Ok(Some(V::Scalar(is_hi)));
                }
                if name == "is_ascii_punctuation" {
                    let k21 = self.b.iconst(Type::I32, 0x21);
                    let k2f = self.b.iconst(Type::I32, 0x2f);
                    let k3a = self.b.iconst(Type::I32, 0x3a);
                    let k40 = self.b.iconst(Type::I32, 0x40);
                    let k5b = self.b.iconst(Type::I32, 0x5b);
                    let k60 = self.b.iconst(Type::I32, 0x60);
                    let k7b = self.b.iconst(Type::I32, 0x7b);
                    let k7e = self.b.iconst(Type::I32, 0x7e);
                    let g1 = self.b.icmp(IntCC::Uge, c32, k21);
                    let l1 = self.b.icmp(IntCC::Ule, c32, k2f);
                    let p1 = self.b.binary(BinaryOp::Band, g1, l1);
                    let g2 = self.b.icmp(IntCC::Uge, c32, k3a);
                    let l2 = self.b.icmp(IntCC::Ule, c32, k40);
                    let p2 = self.b.binary(BinaryOp::Band, g2, l2);
                    let g3 = self.b.icmp(IntCC::Uge, c32, k5b);
                    let l3 = self.b.icmp(IntCC::Ule, c32, k60);
                    let p3 = self.b.binary(BinaryOp::Band, g3, l3);
                    let g4 = self.b.icmp(IntCC::Uge, c32, k7b);
                    let l4 = self.b.icmp(IntCC::Ule, c32, k7e);
                    let p4 = self.b.binary(BinaryOp::Band, g4, l4);
                    let p12 = self.b.binary(BinaryOp::Bor, p1, p2);
                    let p34 = self.b.binary(BinaryOp::Bor, p3, p4);
                    return Ok(Some(V::Scalar(self.b.binary(BinaryOp::Bor, p12, p34))));
                }
                if matches!(name.as_str(), "is_lowercase" | "is_uppercase" | "is_numeric") {
                    let ascii_res = match name.as_str() {
                        "is_lowercase" => is_lo,
                        "is_uppercase" => is_hi,
                        _ => is_dig,
                    };
                    let slow_path = match name.as_str() {
                        "is_lowercase" => "core::unicode::unicode_data::lowercase::lookup_slow",
                        "is_uppercase" => "core::unicode::unicode_data::uppercase::lookup_slow",
                        _ => "core::unicode::unicode_data::n::lookup_slow",
                    };
                    let lim = self.b.iconst(Type::I32, 0x80);
                    let is_non_ascii = self.b.icmp(IntCC::Uge, c32, lim);
                    if let Some(lu_def) = self.world.ext_def_by_path(slow_path)
                        && self.world.ext_mono(lu_def, Tys::UNIT).is_some()
                    {
                        let lu_abi = self.abi_for(lu_def, Tys::UNIT, expr)?;
                        let out_var = self.b.declare_var(Type::I8);
                        let slow_bb = self.b.create_block();
                        let fast_bb = self.b.create_block();
                        let join = self.b.create_block();
                        self.b.brif(is_non_ascii, slow_bb, &[], fast_bb, &[]);
                        self.b.switch_to_block(fast_bb);
                        self.b.def_var(out_var, ascii_res);
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(slow_bb);
                        let sv = self.call_args(&lu_abi, &[(V::Scalar(c32), Tys::CHAR)], Tys::BOOL)?;
                        let sb = self.scalar(sv, Tys::BOOL)?;
                        self.b.def_var(out_var, sb);
                        self.b.jump(join, &[]);
                        self.b.switch_to_block(join);
                        return Ok(Some(V::Scalar(self.b.use_var(out_var))));
                    }
                    return Ok(Some(V::Scalar(ascii_res)));
                }
                if name == "is_ascii_digit" {
                    return Ok(Some(V::Scalar(is_dig)));
                }
                if name == "is_ascii_alphabetic" {
                    return Ok(Some(V::Scalar(is_alpha)));
                }
                if name == "is_ascii_alphanumeric" {
                    return Ok(Some(V::Scalar(self.b.binary(BinaryOp::Bor, is_alpha, is_dig))));
                }
                if name == "is_ascii_whitespace" {
                    let cw1 = self.b.iconst(Type::I32, b' ' as u128);
                    let cw2 = self.b.iconst(Type::I32, 0x09);
                    let cw3 = self.b.iconst(Type::I32, 0x0a);
                    let cw4 = self.b.iconst(Type::I32, 0x0d);
                    let cw5 = self.b.iconst(Type::I32, 0x0c);
                    let w1 = self.b.icmp(IntCC::Eq, c32, cw1);
                    let w2 = self.b.icmp(IntCC::Eq, c32, cw2);
                    let w3 = self.b.icmp(IntCC::Eq, c32, cw3);
                    let w4 = self.b.icmp(IntCC::Eq, c32, cw4);
                    let w5 = self.b.icmp(IntCC::Eq, c32, cw5);
                    let r12 = self.b.binary(BinaryOp::Bor, w1, w2);
                    let r34 = self.b.binary(BinaryOp::Bor, w3, w4);
                    let r14 = self.b.binary(BinaryOp::Bor, r12, r34);
                    return Ok(Some(V::Scalar(self.b.binary(BinaryOp::Bor, r14, w5))));
                }
                let ascii_alnum = if name == "is_alphabetic" {
                    is_alpha
                } else {
                    self.b.binary(BinaryOp::Bor, is_alpha, is_dig)
                };
                let lim = self.b.iconst(Type::I32, 0x80);
                let is_non_ascii = self.b.icmp(IntCC::Uge, c32, lim);
                if let Some(lu_def) = self.world.ext_def_by_path("core::unicode::unicode_data::alphabetic::lookup_slow")
                    && self.world.ext_mono(lu_def, Tys::UNIT).is_some()
                {
                    let lu_abi = self.abi_for(lu_def, Tys::UNIT, expr)?;
                    let out_var = self.b.declare_var(Type::I8);
                    let slow_bb = self.b.create_block();
                    let fast_bb = self.b.create_block();
                    let join = self.b.create_block();
                    self.b.brif(is_non_ascii, slow_bb, &[], fast_bb, &[]);
                    self.b.switch_to_block(fast_bb);
                    self.b.def_var(out_var, ascii_alnum);
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(slow_bb);
                    let sv = self.call_args(&lu_abi, &[(V::Scalar(c32), Tys::CHAR)], Tys::BOOL)?;
                    let sb = self.scalar(sv, Tys::BOOL)?;
                    self.b.def_var(out_var, sb);
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(join);
                    return Ok(Some(V::Scalar(self.b.use_var(out_var))));
                }
                return Ok(Some(V::Scalar(ascii_alnum)));
            }
            if name == "is_ascii" && rk.is_ref() && (ck == K::Str || (ck == K::Slice && self.world.tys.inner(ct) == Tys::U8)) {
                let (sptr, slen) = self.pair(values[0].0, recv_ty)?;
                let zero64 = self.b.iconst(Type::I64, 0);
                let one64 = self.b.iconst(Type::I64, 1);
                let hi80 = self.b.iconst(Type::I8, 0x80);
                let zero8 = self.b.iconst(Type::I8, 0);
                let one8 = self.b.iconst(Type::I8, 1);
                let idx_var = self.b.declare_var(Type::I64);
                let res_var = self.b.declare_var(Type::I8);
                self.b.def_var(idx_var, zero64);
                self.b.def_var(res_var, one8);
                let hdr = self.b.create_block();
                let body = self.b.create_block();
                let fail = self.b.create_block();
                let step = self.b.create_block();
                let done = self.b.create_block();
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(hdr);
                let idx = self.b.use_var(idx_var);
                let more = self.b.icmp(IntCC::Ult, idx, slen);
                self.b.brif(more, body, &[], done, &[]);
                self.b.switch_to_block(body);
                let ip = self.b.cast(CastOp::Bitcast, Type::Ptr, idx);
                let bp = self.b.binary(BinaryOp::Iadd, sptr, ip);
                let bv = self.b.load(Type::I8, MemFlags::aligned(1), bp, 0);
                let masked = self.b.binary(BinaryOp::Band, bv, hi80);
                let non_ascii = self.b.icmp(IntCC::Ne, masked, zero8);
                self.b.brif(non_ascii, fail, &[], step, &[]);
                self.b.switch_to_block(fail);
                self.b.def_var(res_var, zero8);
                self.b.jump(done, &[]);
                self.b.switch_to_block(step);
                let ni = self.b.binary(BinaryOp::Iadd, idx, one64);
                self.b.def_var(idx_var, ni);
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(done);
                return Ok(Some(V::Scalar(self.b.use_var(res_var))));
            }
        }

        if name == "into_inner"
            && values.len() == 1
            && rk == K::Adt
            && self.world.path_small(self.world.tys.a(recv_ty)) == "std::sync::once_lock::OnceLock"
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
            && self.world.path_small(def) == "core::hash::BuildHasher::hash_one"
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
            && (self.world.path_small(def) == "core::hash::Hash::hash"
                || self
                    .world
                    .impl_trait
                    .get(&self.world.def_parent[def as usize])
                    .is_some_and(|&(trait_def, _)| self.world.path_eq(trait_def, "core::hash::Hash")))
        {
            let h_ty = self.world.tys.inner(values[1].1);
            let mut inner = self.world.tys.inner(recv_ty);
            while self.world.tys.kind(inner).is_ref() {
                inner = self.world.tys.inner(inner);
            }
            let builtin = self.can_hash_inner_ty(inner, h_ty).unwrap_or(false);
            let mut hasher_ready = self.is_default_hasher(h_ty);
            if !hasher_ready
                && builtin
                && let Some(hasher_trait) = self.world.path_def("core::hash::Hasher")
                && let Some(w_method) = self.world.trait_method(hasher_trait, "write")
                && let Some((w_fn, w_args)) = self.world.resolve_trait_call(w_method, &[h_ty])
            {
                let w_tuple = self.world.tys.tuple(&w_args);
                hasher_ready = !self.world.ext.def_src.contains_key(&w_fn) || self.world.ext_mono(w_fn, w_tuple).is_some();
            }
            if builtin && hasher_ready {
                let h_slot = self.scalar(values[1].0, values[1].1)?;
                if self.emit_hash_value(values[0].0, recv_ty, h_slot, h_ty, expr)? {
                    return Ok(Some(V::Zst));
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
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "core::hash::BuildHasherDefault"
            && let Some(v) = self.lower_default_of_ty(ret_ty, expr)?
        {
            return Ok(Some(v));
        }

        if values.len() == 1 && name == "len" && ret_ty == Tys::USIZE && rk.is_ref() {
            let inner = self.world.tys.inner(recv_ty);
            if self.world.tys.kind(inner) == K::Adt && matches!(self.lay(recv_ty)?.repr, Repr::Scalar(_)) {
                let addr = self.scalar(values[0].0, recv_ty)?;
                if let Some(out) = self.try_emit_exact_iter_len(addr, inner, expr)? {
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

        if name == "thread" && values.len() == 1 && rk.is_ref() && self.world.tys.kind(ret_ty).is_ref() {
            let handle = self.world.tys.inner(recv_ty);
            if self.world.tys.kind(handle) == K::Adt
                && matches!(
                    self.world.path_small(self.world.tys.a(handle)).as_str(),
                    "std::thread::scoped::ScopedJoinHandle" | "std::thread::join_handle::JoinHandle" | "std::thread::JoinHandle"
                )
            {
                self.world.load_adt(self.world.tys.a(handle));
                let (layout, fields) = self.field_layout(handle, NONE)?;
                if let [inner] = &*fields
                    && let Some((offset, thread)) = self.field_offset_by_name(*inner, "thread")?
                    && self.world.tys.inner(ret_ty) == thread
                {
                    let ptr = self.scalar(values[0].0, recv_ty)?;
                    return Ok(Some(V::Scalar(self.ptr_add(ptr, layout.offsets[0] + offset))));
                }
            }
        }

        if values.len() == 1
            && name == "join"
            && rk == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(recv_ty)).as_str(),
                "std::thread::scoped::ScopedJoinHandle" | "std::thread::join_handle::JoinHandle" | "std::thread::JoinHandle"
            )
            && let Some(v) = self.try_lower_thread_join(values[0], ret_ty, expr)?
        {
            return Ok(Some(v));
        }

        if values.len() == 2
            && name == "stack_size"
            && rk == K::Adt
            && self.world.path_small(self.world.tys.a(recv_ty)) == "std::thread::builder::Builder"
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
            && self.world.path_small(self.world.tys.a(recv_ty)) == "std::thread::builder::Builder"
            && let Some(v) = self.try_lower_builder_spawn(values[0], values[1], None, ret_ty, expr)?
        {
            return Ok(Some(v));
        }

        if values.len() == 3
            && name == "spawn_scoped"
            && rk == K::Adt
            && self.world.path_small(self.world.tys.a(recv_ty)) == "std::thread::builder::Builder"
            && let Some(v) = self.try_lower_builder_spawn(values[0], values[2], Some(values[1]), ret_ty, expr)?
        {
            return Ok(Some(v));
        }

        if values.len() == 2
            && name == "spawn"
            && rk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(recv_ty)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.inner(recv_ty))) == "std::thread::scoped::Scope"
            && let Some(v) = self.try_lower_scope_spawn(values[0], values[1], ret_ty, expr)?
        {
            return Ok(Some(v));
        }

        if values.len() == 1 && name == "into_inner" {
            if rk == K::Adt
                && self.world.path_small(self.world.tys.a(recv_ty)) == "std::sync::poison::PoisonError"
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
                    let write_locked = self.b.iconst(Type::I32, RWLOCK_WRITE_LOCKED);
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
                && matches!(name.as_str(), "try_lock" | "try_write")
                && self.world.tys.kind(ret_ty) == K::Adt
                && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
                && self.world.tys.args_of(ret_ty).len() == 2
            {
                let (state_off, poison_off, locked) = if name == "try_write" {
                    let Some(rw) = self.rwlock_offsets(inner_ty)? else {
                        return Ok(None);
                    };
                    (rw.inner_off + rw.state_off, rw.poison_off, RWLOCK_WRITE_LOCKED)
                } else {
                    let Some(mx) = self.mutex_offsets(inner_ty)? else {
                        return Ok(None);
                    };
                    (mx.inner_off + mx.futex_field_off, mx.poison_off, 1)
                };
                let res_def = self.world.tys.a(ret_ty);
                let guard_ty = self.world.tys.arg(ret_ty, 0);
                let err_ty = self.world.tys.arg(ret_ty, 1);
                if self.world.tys.kind(err_ty) == K::Adt
                    && self.world.path_small(self.world.tys.a(err_ty)) == "std::sync::poison::TryLockError"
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
                            let state_ptr = self.ptr_add(self_ptr, state_off);
                            let zero32 = self.b.iconst(Type::I32, 0);
                            let locked32 = self.b.iconst(Type::I32, locked);
                            let (_, ok) = self
                                .b
                                .atomic_cas(AtomicOrdering::Acquire, AtomicOrdering::Relaxed, state_ptr, zero32, locked32);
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
                            let p_ptr = self.ptr_add(self_ptr, poison_off);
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
                && self.world.path_small(self.world.tys.a(inner_ty)) == "core::sync::atomic::Atomic"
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
                    "swap" | "fetch_add" | "fetch_sub" | "fetch_and" | "fetch_or" | "fetch_xor" | "fetch_min" | "fetch_max"
                        if values.len() == 3 && values[1].1 == elem_ty && ret_ty == elem_ty =>
                    {
                        let signed = self.world.tys.kind(elem_ty).is_signed();
                        let op = match name.as_str() {
                            "swap" => RmwOp::Xchg,
                            "fetch_add" => RmwOp::Add,
                            "fetch_sub" => RmwOp::Sub,
                            "fetch_and" => RmwOp::And,
                            "fetch_or" => RmwOp::Or,
                            "fetch_xor" => RmwOp::Xor,
                            "fetch_min" => {
                                if signed {
                                    RmwOp::Smin
                                } else {
                                    RmwOp::Umin
                                }
                            }
                            "fetch_max" => {
                                if signed {
                                    RmwOp::Smax
                                } else {
                                    RmwOp::Umax
                                }
                            }
                            _ => unreachable!(),
                        };
                        let v = self.scalar(values[1].0, elem_ty)?;
                        let old = self.b.atomic_rmw(op, AtomicOrdering::SeqCst, addr, v);
                        return Ok(Some(V::Scalar(old)));
                    }
                    "try_update" if values.len() == 4 => {
                        return self.lower_atomic_try_update(addr, elem_ty, ir_ty, values, ret_ty, expr);
                    }
                    "compare_exchange" | "compare_exchange_weak"
                        if values.len() == 5 && values[1].1 == elem_ty && values[2].1 == elem_ty =>
                    {
                        if let Some(res_def) = self.world.prelude_def("Result", true)
                            && self.world.tys.kind(ret_ty) == K::Adt
                            && self.world.tys.a(ret_ty) == res_def
                            && self.world.tys.args_of(ret_ty) == [elem_ty, elem_ty]
                            && let (Some(ok_v), Some(err_v)) =
                                (self.adt_variant_by_name(res_def, "Ok"), self.adt_variant_by_name(res_def, "Err"))
                        {
                            let cur = self.scalar(values[1].0, elem_ty)?;
                            let new = self.scalar(values[2].0, elem_ty)?;
                            let (prev, matched) = self.b.atomic_cas(AtomicOrdering::SeqCst, AtomicOrdering::SeqCst, addr, cur, new);
                            let dest = self.dest(ret_ty)?;
                            let ok_bb = self.b.create_block();
                            let err_bb = self.b.create_block();
                            let join = self.b.create_block();
                            self.b.brif(matched, ok_bb, &[], err_bb, &[]);
                            self.b.switch_to_block(ok_bb);
                            let ov = self.construct(ret_ty, ok_v, &[V::Scalar(prev)])?;
                            if let Some(d) = dest {
                                self.store(d, ov, ret_ty)?;
                            }
                            self.b.jump(join, &[]);
                            self.b.switch_to_block(err_bb);
                            let ev = self.construct(ret_ty, err_v, &[V::Scalar(prev)])?;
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
                    _ => {}
                }
            }

            if values.len() == 1
                && matches!(name.as_str(), "notify_one" | "notify_all")
                && ret_ty == Tys::UNIT
                && self.world.tys.kind(inner_ty) == K::Adt
                && self.world.path_small(self.world.tys.a(inner_ty)) == "std::sync::poison::condvar::Condvar"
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
                && self.world.path_small(self.world.tys.a(inner_ty)) == "std::sync::poison::condvar::Condvar"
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

            if values.len() == 3
                && name == "wait_timeout"
                && self.world.tys.kind(inner_ty) == K::Adt
                && self.world.path_small(self.world.tys.a(inner_ty)) == "std::sync::poison::condvar::Condvar"
                && self.world.tys.kind(ret_ty) == K::Adt
                && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
                && self.world.tys.args_of(ret_ty).len() == 2
            {
                let guard_ty = values[1].1;
                let dur_ty = values[2].1;
                let ok_tup_ty = self.world.tys.arg(ret_ty, 0);
                if self.world.tys.kind(ok_tup_ty) == K::Tuple
                    && self.world.tys.args_of(ok_tup_ty).len() == 2
                    && let Some((cv_in_off, cv_in_ty)) = self.field_offset_by_name(inner_ty, "inner")?
                    && let Some((cv_f_off, _)) = self.field_offset_by_name(cv_in_ty, "futex")?
                    && let Some((g_lock_off, g_lock_ref_ty)) = self.field_offset_by_name(guard_ty, "lock")?
                    && self.world.tys.kind(g_lock_ref_ty).is_ref()
                    && let Some(mx) = self.mutex_offsets(self.world.tys.inner(g_lock_ref_ty))?
                    && let Some((secs_off, _)) = self.field_offset_by_name(dur_ty, "secs")?
                    && let Some((nanos_off, _)) = self.field_offset_by_name(dur_ty, "nanos")?
                {
                    let wtr_ty = self.world.tys.arg(ok_tup_ty, 1);
                    let cv_ptr = self.scalar(values[0].0, recv_ty)?;
                    let cv_futex_ptr = self.ptr_add(cv_ptr, cv_in_off + cv_f_off);
                    let g_place = self.spill(values[1].0, guard_ty)?;
                    let g_addr = self.place_addr(g_place, guard_ty, expr)?;
                    let d_place = self.spill(values[2].0, dur_ty)?;
                    let d_addr = self.place_addr(d_place, dur_ty, expr)?;
                    let secs = self.b.load(Type::I64, MemFlags::aligned(8), d_addr, secs_off as i32);
                    let nanos32 = self.b.load(Type::I32, MemFlags::aligned(4), d_addr, nanos_off as i32);
                    let nanos = self.b.cast(CastOp::Zext, Type::I64, nanos32);
                    let ts_slot = self.slot(16, 8)?;
                    self.b.store(MemFlags::aligned(8), secs, ts_slot, 0);
                    self.b.store(MemFlags::aligned(8), nanos, ts_slot, 8);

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
                    let _ = self.emit_futex_syscall(mx_futex_ptr, 129, one32, null_p);
                    self.b.jump(sleep_bb, &[]);

                    self.b.switch_to_block(sleep_bb);
                    let rc = self.emit_futex_syscall(cv_futex_ptr, 128, fv, ts_slot);
                    let neg_one = self.b.iconst(Type::I64, (-1i64) as u64 as u128);
                    let timed_out_v = self.b.icmp(IntCC::Eq, rc, neg_one);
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
                    if self.world.tys.kind(wtr_ty) == K::Adt {
                        self.world.load_adt(self.world.tys.a(wtr_ty));
                    }
                    let wtr_val = V::Scalar(timed_out_v);
                    let ok_val = self.construct(ok_tup_ty, NONE, &[g_out, wtr_val])?;
                    return self.wrap_lock_result(ok_val, ok_tup_ty, poisoned, ret_ty, expr);
                }
            }
            if values.len() == 1
                && name == "is_completed"
                && ret_ty == Tys::BOOL
                && self.world.tys.kind(inner_ty) == K::Adt
                && self.world.path_small(self.world.tys.a(inner_ty)) == "std::sync::once::Once"
                && let Some((once_in_rel, once_in_ty)) = self.field_offset_by_name(inner_ty, "inner")?
                && let Some((sq_rel, _)) = self.field_offset_by_name(once_in_ty, "state_and_queued")?
            {
                let self_ptr = self.scalar(values[0].0, recv_ty)?;
                let state_ptr = self.ptr_add(self_ptr, once_in_rel + sq_rel);
                let st = self.b.atomic_load(Type::I32, AtomicOrdering::Acquire, state_ptr);
                let zero32 = self.b.iconst(Type::I32, 0);
                return Ok(Some(V::Scalar(self.b.icmp(IntCC::Eq, st, zero32))));
            }
            if values.len() == 1
                && name == "unpark"
                && ret_ty == Tys::UNIT
                && self.world.tys.kind(inner_ty) == K::Adt
                && matches!(
                    self.world.path_small(self.world.tys.a(inner_ty)).as_str(),
                    "std::thread::thread::Thread" | "std::thread::Thread"
                )
            {
                let self_ptr = self.scalar(values[0].0, recv_ty)?;
                self.emit_thread_unpark(self_ptr, inner_ty)?;
                return Ok(Some(V::Zst));
            }
            if values.len() == 1
                && name == "duration"
                && self.world.tys.kind(inner_ty) == K::Adt
                && self.world.path_small(self.world.tys.a(inner_ty)) == "std::time::SystemTimeError"
                && self.world.tys.kind(ret_ty) == K::Adt
                && self.world.path_small(self.world.tys.a(ret_ty)) == "core::time::Duration"
                && self.lay(inner_ty)?.size == self.lay(ret_ty)?.size
            {
                let self_ptr = self.scalar(values[0].0, recv_ty)?;
                return self.read(Place::Mem(self_ptr, None), ret_ty).map(Some);
            }
            if values.len() == 1
                && name == "flush"
                && let writer = if self.world.tys.kind(inner_ty).is_ref() {
                    self.world.tys.inner(inner_ty)
                } else {
                    inner_ty
                }
                && self.world.tys.kind(writer) == K::Adt
                && matches!(
                    self.world.path_small(self.world.tys.a(writer)).as_str(),
                    "std::fs::File" | "std::io::pipe::PipeWriter" | "std::net::tcp::TcpStream" | "std::os::unix::net::stream::UnixStream"
                )
                && self.world.tys.kind(ret_ty) == K::Adt
                && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
                && let Some(ok_v) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "Ok")
            {
                return self.construct(ret_ty, ok_v, &[V::Zst]).map(Some);
            }
            if values.len() == 1
                && name == "strong_count"
                && ret_ty == Tys::USIZE
                && let Some(ra) = self.weak_rc_arc_layout(inner_ty)?
            {
                let addr = self.scalar(values[0].0, recv_ty)?;
                let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
                let p64 = self.b.cast(CastOp::Bitcast, Type::I64, inner_ptr);
                let max64 = self.b.iconst(Type::I64, u64::MAX as u128);
                let zero64 = self.b.iconst(Type::I64, 0);
                let is_dang = self.b.icmp(IntCC::Eq, p64, max64);
                let res_var = self.b.declare_var(Type::I64);
                self.b.def_var(res_var, zero64);
                let load_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(is_dang, done_bb, &[], load_bb, &[]);
                self.b.switch_to_block(load_bb);
                let strong_ptr = self.ptr_add(inner_ptr, ra.strong_off);
                let cnt = if ra.is_atomic {
                    self.b.atomic_load(Type::I64, AtomicOrdering::Acquire, strong_ptr)
                } else {
                    self.b.load(Type::I64, MemFlags::aligned(8), strong_ptr, 0)
                };
                self.b.def_var(res_var, cnt);
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(done_bb);
                return Ok(Some(V::Scalar(self.b.use_var(res_var))));
            }
            if values.len() == 1
                && name == "upgrade"
                && let Some(ra) = self.weak_rc_arc_layout(inner_ty)?
                && self.world.tys.kind(ret_ty) == K::Adt
                && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
                && let Some(&arc_ty) = self.world.tys.args_of(ret_ty).first()
                && self.rc_arc_layout(arc_ty)?.is_some()
            {
                let opt_def = self.world.tys.a(ret_ty);
                if let (Some(some_v), Some(none_v)) = (self.adt_variant_by_name(opt_def, "Some"), self.adt_variant_by_name(opt_def, "None"))
                {
                    let addr = self.scalar(values[0].0, recv_ty)?;
                    let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
                    let meta_opt = self.load_rc_arc_meta(addr, &ra);
                    let p64 = self.b.cast(CastOp::Bitcast, Type::I64, inner_ptr);
                    let max64 = self.b.iconst(Type::I64, u64::MAX as u128);
                    let zero64 = self.b.iconst(Type::I64, 0);
                    let one64 = self.b.iconst(Type::I64, 1);
                    let is_dang = self.b.icmp(IntCC::Eq, p64, max64);
                    let dest = self.dest(ret_ty)?;
                    let try_bb = self.b.create_block();
                    let some_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join_bb = self.b.create_block();
                    self.b.brif(is_dang, none_bb, &[], try_bb, &[]);
                    self.b.switch_to_block(try_bb);
                    let strong_ptr = self.ptr_add(inner_ptr, ra.strong_off);
                    if ra.is_atomic {
                        let cas_bb = self.b.create_block();
                        let cur0 = self.b.atomic_load(Type::I64, AtomicOrdering::Relaxed, strong_ptr);
                        let cur_var = self.b.declare_var(Type::I64);
                        self.b.def_var(cur_var, cur0);
                        self.b.jump(cas_bb, &[]);
                        self.b.switch_to_block(cas_bb);
                        let cur = self.b.use_var(cur_var);
                        let is_zero = self.b.icmp(IntCC::Eq, cur, zero64);
                        let do_cas = self.b.create_block();
                        self.b.brif(is_zero, none_bb, &[], do_cas, &[]);
                        self.b.switch_to_block(do_cas);
                        let next = self.b.binary(BinaryOp::Iadd, cur, one64);
                        let (old, ok) = self
                            .b
                            .atomic_cas(AtomicOrdering::Acquire, AtomicOrdering::Relaxed, strong_ptr, cur, next);
                        self.b.def_var(cur_var, old);
                        self.b.brif(ok, some_bb, &[], cas_bb, &[]);
                    } else {
                        let cur = self.b.load(Type::I64, MemFlags::aligned(8), strong_ptr, 0);
                        let is_zero = self.b.icmp(IntCC::Eq, cur, zero64);
                        let inc_bb = self.b.create_block();
                        self.b.brif(is_zero, none_bb, &[], inc_bb, &[]);
                        self.b.switch_to_block(inc_bb);
                        let next = self.b.binary(BinaryOp::Iadd, cur, one64);
                        self.b.store(MemFlags::aligned(8), next, strong_ptr, 0);
                        self.b.jump(some_bb, &[]);
                    }
                    self.b.switch_to_block(some_bb);
                    let arc_v = match meta_opt {
                        Some(m) => V::Pair(inner_ptr, m),
                        None => V::Scalar(inner_ptr),
                    };
                    let sv = self.construct(ret_ty, some_v, &[arc_v])?;
                    if let Some(d) = dest {
                        self.store(d, sv, ret_ty)?;
                    }
                    self.b.jump(join_bb, &[]);
                    self.b.switch_to_block(none_bb);
                    let nv = self.construct(ret_ty, none_v, &[])?;
                    if let Some(d) = dest {
                        self.store(d, nv, ret_ty)?;
                    }
                    self.b.jump(join_bb, &[]);
                    self.b.switch_to_block(join_bb);
                    return match dest {
                        Some(d) => self.read(d, ret_ty).map(Some),
                        None => Ok(Some(V::Zst)),
                    };
                }
            }
            if values.len() == 1
                && name == "id"
                && self.world.tys.kind(inner_ty) == K::Adt
                && matches!(
                    self.world.path_small(self.world.tys.a(inner_ty)).as_str(),
                    "std::thread::thread::Thread" | "std::thread::Thread"
                )
                && let Some((pin_off, pin_ty)) = self.field_offset_by_name(inner_ty, "inner")?
                && let Some((arc_rel, arc_ty)) = self.field_offset_by_name(pin_ty, "pointer")?
                && let Some((th_inner_ty, _, _, _, data_off, _, _, _)) = self.arc_layout(arc_ty)?
                && let Some((id_off, _)) = self.field_offset_by_name(th_inner_ty, "id")?
            {
                let self_ptr = self.scalar(values[0].0, recv_ty)?;
                let arc_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), self_ptr, (pin_off + arc_rel) as i32);
                let id_val = self.b.load(Type::I64, MemFlags::aligned(8), arc_ptr, (data_off + id_off) as i32);
                return Ok(Some(V::Scalar(id_val)));
            }
            if let Some(v) = self.try_lower_std_fs_path_env_method(&name, values, recv_ty, inner_ty, ret_ty, expr)? {
                return Ok(Some(v));
            }
            if values.len() == 2
                && name == "call_once"
                && self.world.tys.kind(inner_ty) == K::Adt
                && self.world.path_small(self.world.tys.a(inner_ty)) == "std::sync::once::Once"
                && ret_ty == Tys::UNIT
                && let Some((once_in_rel, once_in_ty)) = self.field_offset_by_name(inner_ty, "inner")?
                && let Some((sq_rel, _)) = self.field_offset_by_name(once_in_ty, "state_and_queued")?
            {
                let self_ptr = self.scalar(values[0].0, recv_ty)?;
                let state_ptr = self.ptr_add(self_ptr, once_in_rel + sq_rel);
                let complete32 = self.b.iconst(Type::I32, 0);
                let running32 = self.b.iconst(Type::I32, 1);
                let queued32 = self.b.iconst(Type::I32, 4);
                let state_mask32 = self.b.iconst(Type::I32, 3);
                let zero32 = self.b.iconst(Type::I32, 0);
                let null_p = self.b.iconst(Type::Ptr, 0);

                let fast_st = self.b.atomic_load(Type::I32, AtomicOrdering::Acquire, state_ptr);
                let is_done = self.b.icmp(IntCC::Eq, fast_st, complete32);
                let slow_loop = self.b.create_block();
                let check_run = self.b.create_block();
                let wait_bb = self.b.create_block();
                let run_init = self.b.create_block();
                let drop_f_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(is_done, drop_f_bb, &[], slow_loop, &[]);

                self.b.switch_to_block(slow_loop);
                let cur_st = self.b.atomic_load(Type::I32, AtomicOrdering::Acquire, state_ptr);
                let cur_done = self.b.icmp(IntCC::Eq, cur_st, complete32);
                self.b.brif(cur_done, drop_f_bb, &[], check_run, &[]);

                self.b.switch_to_block(check_run);
                let low = self.b.binary(BinaryOp::Band, cur_st, state_mask32);
                let is_running = self.b.icmp(IntCC::Eq, low, running32);
                let try_claim = self.b.create_block();
                self.b.brif(is_running, wait_bb, &[], try_claim, &[]);

                self.b.switch_to_block(wait_bb);
                let is_queued = self.b.binary(BinaryOp::Band, cur_st, queued32);
                let has_q = self.b.icmp(IntCC::Ne, is_queued, zero32);
                let do_wait = self.b.create_block();
                let mark_q = self.b.create_block();
                self.b.brif(has_q, do_wait, &[], mark_q, &[]);

                self.b.switch_to_block(mark_q);
                let queued_st = self.b.binary(BinaryOp::Bor, cur_st, queued32);
                let (_, mq_ok) = self
                    .b
                    .atomic_cas(AtomicOrdering::Relaxed, AtomicOrdering::Relaxed, state_ptr, cur_st, queued_st);
                self.b.brif(mq_ok, do_wait, &[], slow_loop, &[]);

                self.b.switch_to_block(do_wait);
                let wait_val = self.b.binary(BinaryOp::Bor, cur_st, queued32);
                self.emit_futex_syscall(state_ptr, 128, wait_val, null_p);
                self.b.jump(slow_loop, &[]);

                self.b.switch_to_block(try_claim);
                let cur_q = self.b.binary(BinaryOp::Band, cur_st, queued32);
                let new_running = self.b.binary(BinaryOp::Bor, running32, cur_q);
                let (_, claimed) = self
                    .b
                    .atomic_cas(AtomicOrdering::Acquire, AtomicOrdering::Relaxed, state_ptr, cur_st, new_running);
                self.b.brif(claimed, run_init, &[], slow_loop, &[]);

                self.b.switch_to_block(run_init);
                let _ = self.call_callable_val(values[1].0, values[1].1, &[], Tys::UNIT, expr)?;
                if !self.dead() {
                    let prev = self.b.atomic_rmw(RmwOp::Xchg, AtomicOrdering::Release, state_ptr, complete32);
                    let had_q = self.b.binary(BinaryOp::Band, prev, queued32);
                    let need_wake = self.b.icmp(IntCC::Ne, had_q, zero32);
                    let wake_bb = self.b.create_block();
                    self.b.brif(need_wake, wake_bb, &[], done_bb, &[]);
                    self.b.switch_to_block(wake_bb);
                    let i32_max = self.b.iconst(Type::I32, i32::MAX as u128);
                    self.emit_futex_syscall(state_ptr, 129, i32_max, null_p);
                    self.b.jump(done_bb, &[]);
                }

                self.b.switch_to_block(drop_f_bb);
                if self.needs_drop(values[1].1)? {
                    let fp = self.spill(values[1].0, values[1].1)?;
                    let fa = self.place_addr(fp, values[1].1, expr)?;
                    let pad = self.cleanup_pad()?;
                    self.drop_glue(fa, values[1].1, pad)?;
                }
                if !self.dead() {
                    self.b.jump(done_bb, &[]);
                }

                self.b.switch_to_block(done_bb);
                return Ok(Some(V::Zst));
            }
            if values.len() == 1
                && name == "take"
                && rk == K::RefMut
                && self.world.tys.kind(inner_ty) == K::Adt
                && self.world.path_small(self.world.tys.a(inner_ty)) == "std::sync::once_lock::OnceLock"
                && self.world.tys.kind(ret_ty) == K::Adt
                && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
                && self.world.tys.args_of(ret_ty).len() == 1
            {
                let opt_def = self.world.tys.a(ret_ty);
                let val_ty = self.world.tys.arg(ret_ty, 0);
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
                    let inc32 = self.b.iconst(Type::I32, 3);
                    let is_done = self.b.icmp(IntCC::Eq, st, zero32);
                    let dest = self.dest(ret_ty)?;
                    let some_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let join = self.b.create_block();
                    self.b.brif(is_done, some_bb, &[], none_bb, &[]);

                    self.b.switch_to_block(some_bb);
                    self.b.store(MemFlags::aligned(4), inc32, state_ptr, 0);
                    let taken = self.read(Place::Mem(val_ptr, None), val_ty)?;
                    let sv = self.construct(ret_ty, some_v, &[taken])?;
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
                && name == "get"
                && self.world.tys.kind(inner_ty) == K::Adt
                && self.world.path_small(self.world.tys.a(inner_ty)) == "std::sync::once_lock::OnceLock"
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
                && self.world.path_small(self.world.tys.a(inner_ty)) == "std::sync::once_lock::OnceLock"
                && self.world.tys.kind(ret_ty).is_ref()
                && let Some(v) = self.try_lower_once_lock_get_or_init(values[0], values[1], inner_ty, ret_ty, expr)?
            {
                return Ok(Some(v));
            }

            if values.len() == 2
                && name == "set"
                && self.world.tys.kind(inner_ty) == K::Adt
                && self.world.path_small(self.world.tys.a(inner_ty)) == "std::sync::once_lock::OnceLock"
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

            if name == "capacity"
                && values.len() == 1
                && ret_ty == Tys::USIZE
                && let Some(table) = self.hash_map_layout(inner_ty)?.or(self.hash_set_layout(inner_ty)?)
            {
                let ptr = self.scalar(values[0].0, recv_ty)?;
                let items = self.b.load(Type::I64, MemFlags::aligned(8), ptr, table.items_off as i32);
                let growth = self.b.load(Type::I64, MemFlags::aligned(8), ptr, table.growth_off as i32);
                return Ok(Some(V::Scalar(self.b.binary(BinaryOp::Iadd, items, growth))));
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
                    "clear" if values.len() == 1 && ret_ty == Tys::UNIT => {
                        let mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hs.mask_off as i32);
                        let zero64 = self.b.iconst(Type::I64, 0);
                        let one64 = self.b.iconst(Type::I64, 1);
                        let has_tbl = self.b.icmp(IntCC::Ne, mask, zero64);
                        let clear_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        self.b.brif(has_tbl, clear_bb, &[], done_bb, &[]);
                        self.b.switch_to_block(clear_bb);
                        let ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, hs.ctrl_off as i32);
                        let n = self.b.binary(BinaryOp::Iadd, mask, one64);
                        if self.needs_drop(hs.kv_ty)? {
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
                            let bp = self.emit_bucket_ptr(ctrl, i, hs.kv_size);
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(bp, hs.kv_ty, pad)?;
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
                        self.b.store(MemFlags::aligned(8), growth, map_ptr, hs.growth_off as i32);
                        self.b.store(MemFlags::aligned(8), zero64, map_ptr, hs.items_off as i32);
                        self.b.jump(done_bb, &[]);
                        self.b.switch_to_block(done_bb);
                        return Ok(Some(V::Zst));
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
                    "reserve" | "reserve_exact" if values.len() == 2 && values[1].1 == Tys::USIZE && ret_ty == Tys::UNIT => {
                        let Some(alloc_fn) = self.alloc_import("__rust_alloc") else {
                            return Ok(None);
                        };
                        let Some(dealloc_fn) = self.alloc_import("__rust_dealloc") else {
                            return Ok(None);
                        };
                        let additional = self.scalar(values[1].0, Tys::USIZE)?;
                        if self
                            .emit_hashmap_reserve_for(map_ptr, &hs, additional, alloc_fn, dealloc_fn, expr)?
                            .is_none()
                        {
                            return Ok(None);
                        }
                        return Ok(Some(V::Zst));
                    }
                    "iter" | "into_iter" if values.len() == 1 => {
                        if let Some(il) = self.hash_map_iter_layout(ret_ty)? {
                            return self.emit_hashmap_raw_iter_init(map_ptr, &hs, &il, ret_ty);
                        }
                    }
                    "extend" if values.len() == 2 && ret_ty == Tys::UNIT => {
                        return self.try_lower_hash_extend(values, &hs, false, expr);
                    }
                    _ => {}
                }
            }

            if let Some(hm) = self.hash_map_layout(inner_ty)? {
                let map_ptr = self.scalar(values[0].0, recv_ty)?;
                match name.as_str() {
                    "extend" if values.len() == 2 && ret_ty == Tys::UNIT => {
                        return self.try_lower_hash_extend(values, &hm, true, expr);
                    }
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
                    "get" | "get_mut" | "get_key_value" if values.len() == 2 => {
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
                        let item = if name == "get_key_value" {
                            let k_ptr = self.ptr_add(bptr, hm.k_off);
                            V::Pair(k_ptr, v_ptr)
                        } else {
                            V::Scalar(v_ptr)
                        };
                        let sv = self.construct(ret_ty, some_v, &[item])?;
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
                            || self.world.path_small(self.world.tys.a(ret_ty)) != "std::collections::hash::map::Entry"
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
                    "drain" if values.len() == 1 => {
                        if let Some(il) = self.hash_map_iter_layout(ret_ty)?
                            && il.kind == HashMapIterKind::MapDrain
                            && let Some(dv) = self.emit_hashmap_raw_iter_init(map_ptr, &hm, &il, ret_ty)?
                        {
                            let mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.mask_off as i32);
                            let zero64 = self.b.iconst(Type::I64, 0);
                            let one64 = self.b.iconst(Type::I64, 1);
                            let has_tbl = self.b.icmp(IntCC::Ne, mask, zero64);
                            let clr_bb = self.b.create_block();
                            let done_bb = self.b.create_block();
                            self.b.brif(has_tbl, clr_bb, &[], done_bb, &[]);
                            self.b.switch_to_block(clr_bb);
                            let ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, hm.ctrl_off as i32);
                            let empty_b = self.b.iconst(Type::I8, 0xff);
                            let width: u64 = if il.current_group_size == 2 { 16 } else { 8 };
                            let n = self.b.binary(BinaryOp::Iadd, mask, one64);
                            let w_v = self.b.iconst(Type::I64, width as u128);
                            let first_clr = self.b.icmp(IntCC::Ult, n, w_v);
                            let first_len = self.b.select(first_clr, n, w_v);
                            self.b.memset(ctrl, empty_b, first_len);
                            let n_p = self.b.cast(CastOp::Bitcast, Type::Ptr, n);
                            let tail_ptr = self.b.binary(BinaryOp::Iadd, ctrl, n_p);
                            let sixteen = self.b.iconst(Type::I64, 16);
                            self.b.memset(tail_ptr, empty_b, sixteen);
                            let growth = self.emit_bucket_mask_to_capacity(mask);
                            self.b.store(MemFlags::aligned(8), growth, map_ptr, hm.growth_off as i32);
                            self.b.store(MemFlags::aligned(8), zero64, map_ptr, hm.items_off as i32);
                            self.b.jump(done_bb, &[]);
                            self.b.switch_to_block(done_bb);
                            return Ok(Some(dv));
                        }
                    }
                    "iter" | "iter_mut" | "into_iter" | "keys" | "values" | "values_mut" if values.len() == 1 => {
                        if let Some(il) = self.hash_map_iter_layout(ret_ty)? {
                            return self.emit_hashmap_raw_iter_init(map_ptr, &hm, &il, ret_ty);
                        }
                    }
                    "index" if values.len() == 2 && self.world.tys.kind(ret_ty).is_ref() && self.world.tys.inner(ret_ty) == hm.v_ty => {
                        let hb_addr = self.ptr_add(map_ptr, hm.hb_off);
                        let Some(hash) = self.emit_compute_hash(hb_addr, hm.s_ty, values[1].0, values[1].1, expr)? else {
                            return Ok(None);
                        };
                        let ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, hm.ctrl_off as i32);
                        let mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.mask_off as i32);
                        let Some((found, _, bptr)) = self.emit_probe_find(ctrl, mask, hash, &hm, values[1].0, values[1].1, expr)? else {
                            return Ok(None);
                        };
                        let hit_bb = self.b.create_block();
                        let miss_bb = self.b.create_block();
                        self.b.brif(found, hit_bb, &[], miss_bb, &[]);
                        self.b.switch_to_block(miss_bb);
                        self.b.set_cold(miss_bb);
                        self.emit_panic_msg(None, "no entry found for key", expr)?;
                        self.b.switch_to_block(hit_bb);
                        let vptr = self.ptr_add(bptr, hm.v_off);
                        return Ok(Some(V::Scalar(vptr)));
                    }
                    _ => {}
                }
            }
        }
        if rk == K::Adt {
            if name == "into_iter"
                && values.len() == 1
                && let Some(hm) = self.hash_map_layout(recv_ty)?.or(self.hash_set_layout(recv_ty)?)
                && let Some(il) = self.hash_map_iter_layout(ret_ty)?
            {
                let place = self.spill(values[0].0, recv_ty)?;
                let map_ptr = self.place_addr(place, recv_ty, expr)?;
                return self.emit_hashmap_raw_iter_init(map_ptr, &hm, &il, ret_ty);
            }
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
                    if name == "and_modify" && values.len() == 2 && ret_ty == recv_ty {
                        let ep = self.spill(values[0].0, recv_ty)?;
                        let is_occ = self
                            .variant_test(ep, recv_ty, occ_v)?
                            .ok_or(crate::Error::Unsupported("Entry::Occupied", expr))?;
                        let occ_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        self.b.brif(is_occ, occ_bb, &[], done_bb, &[]);
                        self.b.switch_to_block(occ_bb);
                        let op = self.project_field_any(ep, recv_ty, occ_v, 0, expr)?;
                        let oaddr = self.place_addr(op, occ_ftys[0], expr)?;
                        let bptr = self.emit_occupied_bucket_ptr(oaddr, &ol);
                        let vptr = self.ptr_add(bptr, ol.v_off);
                        let vmut_ty = self.world.tys.reference(ol.v_ty, true);
                        let _ = self.call_callable_val(values[1].0, values[1].1, &[(V::Scalar(vptr), vmut_ty)], Tys::UNIT, expr)?;
                        if !self.dead() {
                            self.b.jump(done_bb, &[]);
                        }
                        self.b.switch_to_block(done_bb);
                        return self.read(ep, ret_ty).map(Some);
                    }
                    if matches!(name.as_str(), "or_insert_with" | "or_insert_with_key") && values.len() == 2 {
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
                        if self.needs_drop(values[1].1)? {
                            let fp = self.spill(values[1].0, values[1].1)?;
                            let fa = self.place_addr(fp, values[1].1, expr)?;
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(fa, values[1].1, pad)?;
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
                        let v_val = if name == "or_insert_with_key" {
                            let k_ref = self.world.tys.reference(vl.k_ty, false);
                            self.call_callable_val(values[1].0, values[1].1, &[(V::Scalar(k_addr), k_ref)], vl.v_ty, expr)?
                        } else {
                            self.call_callable_val(values[1].0, values[1].1, &[], vl.v_ty, expr)?
                        };
                        if !self.dead() {
                            let ins_vptr = self.emit_raw_table_insert_vacant(table_ptr, &vl, hash, k_addr, v_val)?;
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
            if let Some(ol) = self.hashmap_occupied_layout(recv_ty)?
                && name == "into_mut"
                && values.len() == 1
            {
                let op = self.spill(values[0].0, recv_ty)?;
                let oaddr = self.place_addr(op, recv_ty, expr)?;
                let bptr = self.emit_occupied_bucket_ptr(oaddr, &ol);
                return Ok(Some(V::Scalar(self.ptr_add(bptr, ol.v_off))));
            }
        }
        if rk.is_ref() {
            let inner = self.world.tys.inner(recv_ty);
            if name == "key"
                && values.len() == 1
                && self.world.tys.kind(inner) == K::Adt
                && let adt = self.world.tys.a(inner)
                && self.world.path_eq(adt, "std::collections::hash::map::Entry")
                && let Some(occ) = self.adt_variant_by_name(adt, "Occupied")
                && let Some(vac) = self.adt_variant_by_name(adt, "Vacant")
                && let (_, occupied) = self.field_layout(inner, occ)?
                && let (_, vacant) = self.field_layout(inner, vac)?
                && let ([occupied], [vacant]) = (&*occupied, &*vacant)
                && let Some(ol) = self.hashmap_occupied_layout(*occupied)?
                && let Some(vl) = self.hashmap_vacant_layout(*vacant)?
                && ret_ty == self.world.tys.reference(vl.k_ty, false)
            {
                let entry = Place::Mem(self.scalar(values[0].0, recv_ty)?, None);
                let test = self
                    .variant_test(entry, inner, occ)?
                    .ok_or(Error::Unsupported("Entry discriminant", expr))?;
                let found = self.b.create_block();
                let empty = self.b.create_block();
                let done = self.b.create_block();
                let key = self.b.append_block_param(done, Type::Ptr);
                self.b.brif(test, found, &[], empty, &[]);
                self.b.switch_to_block(found);
                let field = self.project_field_any(entry, inner, occ, 0, expr)?;
                let addr = self.place_addr(field, *occupied, expr)?;
                let bucket = self.emit_occupied_bucket_ptr(addr, &ol);
                let ptr = self.ptr_add(bucket, ol.k_off);
                self.b.jump(done, &[ptr]);
                self.b.switch_to_block(empty);
                let field = self.project_field_any(entry, inner, vac, 0, expr)?;
                let addr = self.place_addr(field, *vacant, expr)?;
                let ptr = self.ptr_add(addr, vl.key_off);
                self.b.jump(done, &[ptr]);
                self.b.switch_to_block(done);
                return Ok(Some(V::Scalar(key)));
            }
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
        if self.world.tys.kind(os_ty) != K::Adt || self.world.path_small(self.world.tys.a(os_ty)) != "std::ffi::os_str::OsString" {
            return Ok(None);
        }
        let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
            return Ok(None);
        };
        let Some(none_v) = self.adt_variant_by_name(opt_def, "None") else {
            return Ok(None);
        };
        let Some((kptr, klen, drop_k)) = self.extract_as_bytes_arg((key_val, key_ty), expr)? else {
            return Ok(None);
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

        if self.vec_field_offsets(vec_ty)?.is_none() {
            return Ok(None);
        }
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
        if let Some((da, dt)) = drop_k {
            self.drop_glue(da, dt, None)?;
        }
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    pub(super) fn is_rc_arc_str(&mut self, ty: Ty) -> bool {
        matches!(self.rc_arc_layout(ty), Ok(Some(ra)) if ra.elem_ty == Tys::STR)
    }

    pub(super) fn rc_arc_vec_ty(&mut self, ty: Ty) -> R<Option<Ty>> {
        if let Some(ra) = self.rc_arc_layout(ty)?
            && self.world.tys.kind(ra.elem_ty) == K::Adt
            && self.world.prelude_def("Vec", true) == Some(self.world.tys.a(ra.elem_ty))
        {
            return Ok(Some(ra.elem_ty));
        }
        Ok(None)
    }

    pub(super) fn rc_arc_layout(&mut self, ty: Ty) -> R<Option<RcArcLayout>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let def = self.world.tys.a(ty);
        let p = self.world.path_small(def);
        let is_atomic = match p.as_str() {
            "alloc::rcs::arc::Arc" | "alloc::sync::Arc" => true,
            "alloc::rcs::rc::Rc" | "alloc::rc::Rc" => false,
            _ => return Ok(None),
        };
        let args = self.world.tys.args_of(ty).to_vec();
        if args.is_empty() {
            return Ok(None);
        }
        let elem_ty = args[0];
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
        let ek = self.world.tys.kind(elem_ty);
        if let Some(tail) = self.slice_backed_pointee(elem_ty)? {
            let slice_elem_ty = if tail == Tys::STR { Tys::U8 } else { self.world.tys.inner(tail) };
            let elem_lay = self.lay(slice_elem_ty)?;
            if self.is_truly_unsized(slice_elem_ty)? {
                return Ok(None);
            }
            let ea = u64::from(elem_lay.align.max(1));
            let inner_align = elem_lay.align.max(8);
            let data_off = (16 + ea - 1) & !(ea - 1);
            return Ok(Some(RcArcLayout {
                elem_ty,
                slice_elem_ty: Some(slice_elem_ty),
                strong_off: 0,
                weak_off: 8,
                data_off,
                fixed_size: 0,
                inner_align,
                is_atomic,
                is_system,
                is_dyn: false,
            }));
        }
        if ek == K::Dyn {
            return Ok(Some(RcArcLayout {
                elem_ty,
                slice_elem_ty: None,
                strong_off: 0,
                weak_off: 8,
                data_off: 16,
                fixed_size: 0,
                inner_align: 8,
                is_atomic,
                is_system,
                is_dyn: true,
            }));
        }
        if self.is_truly_unsized(elem_ty)? {
            return Ok(None);
        }
        let inner_ty = self.world.tys.arg(ptr_ty, 0);
        let Some((strong_off, _)) = self.field_offset_by_name(inner_ty, "strong")? else {
            return Ok(None);
        };
        let Some((weak_off, _)) = self.field_offset_by_name(inner_ty, "weak")? else {
            return Ok(None);
        };
        let data_field = self
            .field_offset_by_name(inner_ty, "data")?
            .or(self.field_offset_by_name(inner_ty, "value")?);
        let Some((data_off, _)) = data_field else {
            return Ok(None);
        };
        let inner_lay = self.lay(inner_ty)?;
        Ok(Some(RcArcLayout {
            elem_ty,
            slice_elem_ty: None,
            strong_off,
            weak_off,
            data_off,
            fixed_size: inner_lay.size,
            inner_align: inner_lay.align,
            is_atomic,
            is_system,
            is_dyn: false,
        }))
    }

    fn emit_rc_arc_dyn_data_ptr(&mut self, inner_ptr: Value, vtable: Value) -> (Value, Value, Value) {
        let align = self.b.load(Type::I64, MemFlags::aligned(8), vtable, 16);
        let one64 = self.b.iconst(Type::I64, 1);
        let am1 = self.b.binary(BinaryOp::Isub, align, one64);
        let sixteen = self.b.iconst(Type::I64, 16);
        let sum = self.b.binary(BinaryOp::Iadd, sixteen, am1);
        let neg1 = self.b.iconst(Type::I64, u64::MAX as u128);
        let mask = self.b.binary(BinaryOp::Bxor, am1, neg1);
        let data_off = self.b.binary(BinaryOp::Band, sum, mask);
        let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, data_off);
        let data_ptr = self.b.binary(BinaryOp::Iadd, inner_ptr, off_p);
        (data_ptr, data_off, align)
    }

    #[allow(clippy::type_complexity)]
    fn arc_layout(&mut self, ty: Ty) -> R<Option<(Ty, Ty, u64, u64, u64, u64, u32, bool)>> {
        let Some(ra) = self.rc_arc_layout(ty)? else {
            return Ok(None);
        };
        if !ra.is_atomic || ra.slice_elem_ty.is_some() || ra.is_dyn {
            return Ok(None);
        }
        let Some((_, ptr_ty)) = self.field_offset_by_name(ty, "ptr")? else {
            return Ok(None);
        };
        let inner_ty = self.world.tys.arg(ptr_ty, 0);
        Ok(Some((
            ra.elem_ty,
            inner_ty,
            ra.strong_off,
            ra.weak_off,
            ra.data_off,
            ra.fixed_size,
            ra.inner_align,
            ra.is_system,
        )))
    }

    pub(super) fn emit_rc_arc_alloc_size(&mut self, ra: &RcArcLayout, len: Value) -> R<Value> {
        let Some(u_ty) = ra.slice_elem_ty else {
            return Ok(self.b.iconst(Type::I64, ra.fixed_size as u128));
        };
        let u_lay = self.lay(u_ty)?;
        let doff = self.b.iconst(Type::I64, ra.data_off as u128);
        let raw = if u_lay.size == 0 {
            doff
        } else {
            let usz = self.b.iconst(Type::I64, u_lay.size as u128);
            let bytes = self.b.binary(BinaryOp::Imul, len, usz);
            self.b.binary(BinaryOp::Iadd, doff, bytes)
        };
        let align_m1 = u64::from(ra.inner_align.max(1) - 1);
        if align_m1 == 0 {
            return Ok(raw);
        }
        let am1 = self.b.iconst(Type::I64, align_m1 as u128);
        let mask = self.b.iconst(Type::I64, (!align_m1) as u128);
        let up = self.b.binary(BinaryOp::Iadd, raw, am1);
        Ok(self.b.binary(BinaryOp::Band, up, mask))
    }

    fn alloc_rc_arc_sized(&mut self, ra: &RcArcLayout) -> Option<Value> {
        let alloc_fn = self.alloc_import("__rust_alloc")?;
        let sz = self.b.iconst(Type::I64, ra.fixed_size.max(1) as u128);
        let al = self.b.iconst(Type::I64, ra.inner_align.max(1) as u128);
        let inner_ptr = self.b.call(alloc_fn, &[sz, al], &[Type::Ptr])[0];
        let null = self.b.iconst(Type::Ptr, 0);
        let failed = self.b.icmp(IntCC::Eq, inner_ptr, null);
        let fail = self.b.create_block();
        let init = self.b.create_block();
        self.b.brif(failed, fail, &[], init, &[]);
        self.b.switch_to_block(fail);
        self.b.set_cold(fail);
        self.b.trap();
        self.b.switch_to_block(init);
        let one64 = self.b.iconst(Type::I64, 1);
        self.b.store(MemFlags::aligned(8), one64, inner_ptr, ra.strong_off as i32);
        self.b.store(MemFlags::aligned(8), one64, inner_ptr, ra.weak_off as i32);
        Some(inner_ptr)
    }

    fn load_rc_arc_meta(&mut self, ptr: Value, ra: &RcArcLayout) -> Option<Value> {
        if ra.is_dyn {
            Some(self.b.load(Type::Ptr, MemFlags::aligned(8), ptr, 8))
        } else if ra.slice_elem_ty.is_some() {
            Some(self.b.load(Type::I64, MemFlags::aligned(8), ptr, 8))
        } else {
            None
        }
    }

    pub(super) fn emit_rc_arc_new_sized(&mut self, ra: &RcArcLayout, val: V) -> R<Option<V>> {
        let Some(inner_ptr) = self.alloc_rc_arc_sized(ra) else {
            return Ok(None);
        };
        let data_ptr = self.ptr_add(inner_ptr, ra.data_off);
        self.store(Place::Mem(data_ptr, None), val, ra.elem_ty)?;
        Ok(Some(V::Scalar(inner_ptr)))
    }

    pub(super) fn try_lower_rc_arc_clone(&mut self, ptr: Value, ty: Ty) -> R<Option<V>> {
        let Some(ra) = self.rc_arc_layout(ty)? else {
            return Ok(None);
        };
        let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), ptr, 0);
        let strong_ptr = self.ptr_add(inner_ptr, ra.strong_off);
        let one64 = self.b.iconst(Type::I64, 1);
        if ra.is_atomic {
            let _ = self.b.atomic_rmw(RmwOp::Add, AtomicOrdering::Relaxed, strong_ptr, one64);
        } else {
            let cur = self.b.load(Type::I64, MemFlags::aligned(8), strong_ptr, 0);
            let next = self.b.binary(BinaryOp::Iadd, cur, one64);
            self.b.store(MemFlags::aligned(8), next, strong_ptr, 0);
        }
        if let Some(meta) = self.load_rc_arc_meta(ptr, &ra) {
            return Ok(Some(V::Pair(inner_ptr, meta)));
        }
        Ok(Some(V::Scalar(inner_ptr)))
    }

    pub(super) fn try_lower_rc_arc_from(&mut self, val: V, src_ty: Ty, dst_ty: Ty, expr: u32) -> R<Option<V>> {
        let Some(ra) = self.rc_arc_layout(dst_ty)? else {
            return Ok(None);
        };
        if ra.is_system || ra.is_dyn {
            return Ok(None);
        }
        let Some(u_ty) = ra.slice_elem_ty else {
            if src_ty == ra.elem_ty {
                return self.emit_rc_arc_new_sized(&ra, val);
            }
            return Ok(None);
        };
        if !matches!(self.world.tys.kind(ra.elem_ty), K::Str | K::Slice) {
            return Ok(None);
        }
        let Some(alloc_fn) = self.alloc_import("__rust_alloc") else {
            return Ok(None);
        };
        let u_lay = self.lay(u_ty)?;
        let sk = self.world.tys.kind(src_ty);
        let one64 = self.b.iconst(Type::I64, 1);
        let al = self.b.iconst(Type::I64, ra.inner_align.max(1) as u128);

        let owned = if sk == K::Adt
            && self.world.lang_def("owned_box") == Some(self.world.tys.a(src_ty))
            && ra.elem_ty == Tys::STR
            && self.world.tys.args_of(src_ty).first() == Some(&ra.elem_ty)
            && self.uses_global_allocator(src_ty)
            && self.uses_global_allocator(dst_ty)
        {
            let str_ref = self.world.tys.reference(Tys::STR, false);
            let (size, align, _) = self.lay_basic(str_ref)?;
            let boxed = self.lay(src_ty)?;
            if boxed.size != size || boxed.align < align || boxed.offsets.first().is_some_and(|&offset| offset != 0) {
                return Ok(None);
            }
            let (ptr, len) = self.pair(val, str_ref)?;
            Some((ptr, len, len))
        } else if let Some((ptr_off, cap_off, len_off, vec_elem)) = self.vec_field_offsets(src_ty)?
            && vec_elem == u_ty
        {
            let vp = self.spill(val, src_ty)?;
            let va = self.place_addr(vp, src_ty, expr)?;
            let src_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), va, ptr_off as i32);
            let src_cap = self.b.load(Type::I64, MemFlags::aligned(8), va, cap_off as i32);
            let src_len = self.b.load(Type::I64, MemFlags::aligned(8), va, len_off as i32);
            Some((src_ptr, src_cap, src_len))
        } else {
            None
        };
        if let Some((src_ptr, src_cap, src_len)) = owned {
            let Some(dealloc_fn) = self.alloc_import("__rust_dealloc") else {
                return Ok(None);
            };
            let alloc_sz = self.emit_rc_arc_alloc_size(&ra, src_len)?;
            let max_size = self.b.iconst(Type::I64, i64::MAX as u128);
            let too_large = self.b.icmp(IntCC::Ugt, alloc_sz, max_size);
            let fail = self.b.create_block();
            let allocate = self.b.create_block();
            let init = self.b.create_block();
            self.b.brif(too_large, fail, &[], allocate, &[]);
            self.b.switch_to_block(allocate);
            let inner_ptr = self.b.call(alloc_fn, &[alloc_sz, al], &[Type::Ptr])[0];
            let null = self.b.iconst(Type::Ptr, 0);
            let failed = self.b.icmp(IntCC::Eq, inner_ptr, null);
            self.b.brif(failed, fail, &[], init, &[]);
            self.b.switch_to_block(fail);
            self.b.set_cold(fail);
            self.b.trap();
            self.b.switch_to_block(init);
            self.b.store(MemFlags::aligned(8), one64, inner_ptr, ra.strong_off as i32);
            self.b.store(MemFlags::aligned(8), one64, inner_ptr, ra.weak_off as i32);
            if u_lay.size > 0 {
                let zero64 = self.b.iconst(Type::I64, 0);
                let usz = self.b.iconst(Type::I64, u_lay.size as u128);
                let has_elems = self.b.icmp(IntCC::Ne, src_len, zero64);
                let cp_bb = self.b.create_block();
                let after_cp = self.b.create_block();
                self.b.brif(has_elems, cp_bb, &[], after_cp, &[]);
                self.b.switch_to_block(cp_bb);
                let data_ptr = self.ptr_add(inner_ptr, ra.data_off);
                let nbytes = self.b.binary(BinaryOp::Imul, src_len, usz);
                self.b.memcpy(data_ptr, src_ptr, nbytes);
                self.b.jump(after_cp, &[]);
                self.b.switch_to_block(after_cp);
                let has_cap = self.b.icmp(IntCC::Ne, src_cap, zero64);
                let free_bb = self.b.create_block();
                let done_bb = self.b.create_block();
                self.b.brif(has_cap, free_bb, &[], done_bb, &[]);
                self.b.switch_to_block(free_bb);
                let cap_bytes = self.b.binary(BinaryOp::Imul, src_cap, usz);
                let ual = self.b.iconst(Type::I64, u_lay.align.max(1) as u128);
                self.b.call(dealloc_fn, &[src_ptr, cap_bytes, ual], &[]);
                self.b.jump(done_bb, &[]);
                self.b.switch_to_block(done_bb);
            }
            return Ok(Some(V::Pair(inner_ptr, src_len)));
        }

        if sk == K::Array && self.world.tys.inner(src_ty) == u_ty {
            let n = self.world.tys.b(src_ty) as u64;
            let len_v = self.b.iconst(Type::I64, n as u128);
            let alloc_sz = self.emit_rc_arc_alloc_size(&ra, len_v)?;
            let inner_ptr = self.b.call(alloc_fn, &[alloc_sz, al], &[Type::Ptr])[0];
            self.b.store(MemFlags::aligned(8), one64, inner_ptr, ra.strong_off as i32);
            self.b.store(MemFlags::aligned(8), one64, inner_ptr, ra.weak_off as i32);
            if n > 0 && u_lay.size > 0 {
                let ap = self.spill(val, src_ty)?;
                let aa = self.place_addr(ap, src_ty, expr)?;
                let data_ptr = self.ptr_add(inner_ptr, ra.data_off);
                let nbytes = self.b.iconst(Type::I64, (n * u_lay.size) as u128);
                self.b.memcpy(data_ptr, aa, nbytes);
            }
            return Ok(Some(V::Pair(inner_ptr, len_v)));
        }

        if sk.is_ref() {
            let inner_s = self.world.tys.inner(src_ty);
            let ok_slice = (ra.elem_ty == Tys::STR && inner_s == Tys::STR)
                || (self.world.tys.kind(inner_s) == K::Slice && self.world.tys.inner(inner_s) == u_ty);
            if ok_slice && self.is_bitwise_copy(u_ty) {
                let (sptr, slen) = self.pair(val, src_ty)?;
                let alloc_sz = self.emit_rc_arc_alloc_size(&ra, slen)?;
                let inner_ptr = self.b.call(alloc_fn, &[alloc_sz, al], &[Type::Ptr])[0];
                self.b.store(MemFlags::aligned(8), one64, inner_ptr, ra.strong_off as i32);
                self.b.store(MemFlags::aligned(8), one64, inner_ptr, ra.weak_off as i32);
                if u_lay.size > 0 {
                    let zero64 = self.b.iconst(Type::I64, 0);
                    let has_elems = self.b.icmp(IntCC::Ne, slen, zero64);
                    let cp_bb = self.b.create_block();
                    let after_cp = self.b.create_block();
                    self.b.brif(has_elems, cp_bb, &[], after_cp, &[]);
                    self.b.switch_to_block(cp_bb);
                    let data_ptr = self.ptr_add(inner_ptr, ra.data_off);
                    let usz = self.b.iconst(Type::I64, u_lay.size as u128);
                    let nbytes = self.b.binary(BinaryOp::Imul, slen, usz);
                    self.b.memcpy(data_ptr, sptr, nbytes);
                    self.b.jump(after_cp, &[]);
                    self.b.switch_to_block(after_cp);
                }
                return Ok(Some(V::Pair(inner_ptr, slen)));
            }
        }
        Ok(None)
    }

    #[inline(never)]
    fn try_drop_arc(&mut self, addr: Value, ty: Ty, state: &mut DropState) -> R<bool> {
        let Some(ra) = self.rc_arc_layout(ty)? else {
            return Ok(false);
        };
        let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
        let len_opt = if ra.slice_elem_ty.is_some() {
            Some(self.b.load(Type::I64, MemFlags::aligned(8), addr, 8))
        } else {
            None
        };
        let vtable_opt = if ra.is_dyn {
            Some(self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 8))
        } else {
            None
        };
        let strong_ptr = self.ptr_add(inner_ptr, ra.strong_off);
        let one64 = self.b.iconst(Type::I64, 1);
        let old_strong = if ra.is_atomic {
            self.b.atomic_rmw(RmwOp::Sub, AtomicOrdering::AcqRel, strong_ptr, one64)
        } else {
            let cur = self.b.load(Type::I64, MemFlags::aligned(8), strong_ptr, 0);
            let dec = self.b.binary(BinaryOp::Isub, cur, one64);
            self.b.store(MemFlags::aligned(8), dec, strong_ptr, 0);
            cur
        };
        let is_last_strong = self.b.icmp(IntCC::Eq, old_strong, one64);
        let drop_data_bb = self.b.create_block();
        let dec_weak_bb = self.b.create_block();
        let free_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(is_last_strong, drop_data_bb, &[], done_bb, &[]);

        self.b.switch_to_block(drop_data_bb);
        if let Some(vtable) = vtable_opt {
            let (data_ptr, _, _) = self.emit_rc_arc_dyn_data_ptr(inner_ptr, vtable);
            let drop_fn = self.b.load(Type::Ptr, MemFlags::aligned(8), vtable, 0);
            let null_ptr = self.b.iconst(Type::Ptr, 0);
            let has_drop = self.b.icmp(IntCC::Ne, drop_fn, null_ptr);
            let call_drop_bb = self.b.create_block();
            self.b.brif(has_drop, call_drop_bb, &[], dec_weak_bb, &[]);
            self.b.switch_to_block(call_drop_bb);
            let drop_sig = self.module.add_sig(Signature::new(&[Type::Ptr], &[]));
            self.b.call_indirect(drop_sig, drop_fn, &[data_ptr], &[]);
            self.b.jump(dec_weak_bb, &[]);
        } else if let Some(u_ty) = ra.slice_elem_ty {
            if self.needs_drop(u_ty)? {
                let u_lay = self.lay(u_ty)?;
                let len = len_opt.unwrap();
                let data_ptr = self.ptr_add(inner_ptr, ra.data_off);
                let idx_var = self.b.declare_var(Type::I64);
                let zero64 = self.b.iconst(Type::I64, 0);
                self.b.def_var(idx_var, zero64);
                let dhdr = self.b.create_block();
                let dbody = self.b.create_block();
                self.b.jump(dhdr, &[]);
                self.b.switch_to_block(dhdr);
                let idx = self.b.use_var(idx_var);
                let more = self.b.icmp(IntCC::Ult, idx, len);
                self.b.brif(more, dbody, &[], dec_weak_bb, &[]);
                self.b.switch_to_block(dbody);
                let ep = if u_lay.size == 0 {
                    data_ptr
                } else {
                    let usz = self.b.iconst(Type::I64, u_lay.size as u128);
                    let off = self.b.binary(BinaryOp::Imul, idx, usz);
                    let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                    self.b.binary(BinaryOp::Iadd, data_ptr, off_p)
                };
                state.depth += 1;
                self.drop_glue_depth(ep, u_ty, state)?;
                state.depth -= 1;
                if !self.dead() {
                    let nidx = self.b.binary(BinaryOp::Iadd, idx, one64);
                    self.b.def_var(idx_var, nidx);
                    self.b.jump(dhdr, &[]);
                }
            } else {
                self.b.jump(dec_weak_bb, &[]);
            }
        } else {
            if self.needs_drop(ra.elem_ty)? {
                let data_ptr = self.ptr_add(inner_ptr, ra.data_off);
                state.depth += 1;
                self.drop_glue_depth(data_ptr, ra.elem_ty, state)?;
                state.depth -= 1;
            }
            if !self.dead() {
                self.b.jump(dec_weak_bb, &[]);
            }
        }

        self.b.switch_to_block(dec_weak_bb);
        let weak_ptr = self.ptr_add(inner_ptr, ra.weak_off);
        let old_weak = if ra.is_atomic {
            self.b.atomic_rmw(RmwOp::Sub, AtomicOrdering::AcqRel, weak_ptr, one64)
        } else {
            let cur = self.b.load(Type::I64, MemFlags::aligned(8), weak_ptr, 0);
            let dec = self.b.binary(BinaryOp::Isub, cur, one64);
            self.b.store(MemFlags::aligned(8), dec, weak_ptr, 0);
            cur
        };
        let is_last_weak = self.b.icmp(IntCC::Eq, old_weak, one64);
        self.b.brif(is_last_weak, free_bb, &[], done_bb, &[]);

        self.b.switch_to_block(free_bb);
        if let Some(vtable) = vtable_opt {
            if !ra.is_system
                && let Some(dealloc_fn) = self.alloc_import("__rust_dealloc")
            {
                let (_, data_off, align) = self.emit_rc_arc_dyn_data_ptr(inner_ptr, vtable);
                let data_size = self.b.load(Type::I64, MemFlags::aligned(8), vtable, 8);
                let eight = self.b.iconst(Type::I64, 8);
                let gt8 = self.b.icmp(IntCC::Ugt, align, eight);
                let inner_align = self.b.select(gt8, align, eight);
                let iam1 = self.b.binary(BinaryOp::Isub, inner_align, one64);
                let neg1 = self.b.iconst(Type::I64, u64::MAX as u128);
                let imask = self.b.binary(BinaryOp::Bxor, iam1, neg1);
                let raw_sz = self.b.binary(BinaryOp::Iadd, data_off, data_size);
                let up_sz = self.b.binary(BinaryOp::Iadd, raw_sz, iam1);
                let alloc_sz = self.b.binary(BinaryOp::Band, up_sz, imask);
                self.b.call(dealloc_fn, &[inner_ptr, alloc_sz, inner_align], &[]);
            }
        } else if ra.slice_elem_ty.is_some() || ra.fixed_size > 0 {
            if ra.is_system {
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
                let len_v = len_opt.unwrap_or_else(|| self.b.iconst(Type::I64, 0));
                let sz = self.emit_rc_arc_alloc_size(&ra, len_v)?;
                let al = self.b.iconst(Type::I64, ra.inner_align.max(1) as u128);
                self.b.call(dealloc_fn, &[inner_ptr, sz, al], &[]);
            }
        }
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        Ok(true)
    }

    pub(super) fn weak_rc_arc_layout(&mut self, ty: Ty) -> R<Option<RcArcLayout>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let def = self.world.tys.a(ty);
        let p = self.world.path_small(def);
        let is_atomic = match p.as_str() {
            "alloc::rcs::arc::Weak" | "alloc::sync::Weak" => true,
            "alloc::rcs::rc::Weak" | "alloc::rc::Weak" => false,
            _ => return Ok(None),
        };
        let args = self.world.tys.args_of(ty).to_vec();
        if args.is_empty() {
            return Ok(None);
        }
        let elem_ty = args[0];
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
        let ek = self.world.tys.kind(elem_ty);
        if matches!(ek, K::Slice | K::Str) {
            let slice_elem_ty = if ek == K::Str { Tys::U8 } else { self.world.tys.inner(elem_ty) };
            let elem_lay = self.lay(slice_elem_ty)?;
            if self.is_truly_unsized(slice_elem_ty)? {
                return Ok(None);
            }
            let ea = u64::from(elem_lay.align.max(1));
            let inner_align = elem_lay.align.max(8);
            let data_off = (16 + ea - 1) & !(ea - 1);
            return Ok(Some(RcArcLayout {
                elem_ty,
                slice_elem_ty: Some(slice_elem_ty),
                strong_off: 0,
                weak_off: 8,
                data_off,
                fixed_size: 0,
                inner_align,
                is_atomic,
                is_system,
                is_dyn: false,
            }));
        }
        if ek == K::Dyn {
            return Ok(Some(RcArcLayout {
                elem_ty,
                slice_elem_ty: None,
                strong_off: 0,
                weak_off: 8,
                data_off: 16,
                fixed_size: 0,
                inner_align: 8,
                is_atomic,
                is_system,
                is_dyn: true,
            }));
        }
        if self.is_truly_unsized(elem_ty)? {
            return Ok(None);
        }
        let inner_ty = self.world.tys.arg(ptr_ty, 0);
        let Some((strong_off, _)) = self.field_offset_by_name(inner_ty, "strong")? else {
            return Ok(None);
        };
        let Some((weak_off, _)) = self.field_offset_by_name(inner_ty, "weak")? else {
            return Ok(None);
        };
        let data_field = self
            .field_offset_by_name(inner_ty, "data")?
            .or(self.field_offset_by_name(inner_ty, "value")?);
        let Some((data_off, _)) = data_field else {
            return Ok(None);
        };
        let inner_lay = self.lay(inner_ty)?;
        Ok(Some(RcArcLayout {
            elem_ty,
            slice_elem_ty: None,
            strong_off,
            weak_off,
            data_off,
            fixed_size: inner_lay.size,
            inner_align: inner_lay.align.max(8),
            is_atomic,
            is_system,
            is_dyn: false,
        }))
    }

    pub(super) fn try_lower_weak_clone(&mut self, ptr: Value, ty: Ty) -> R<Option<V>> {
        let Some(ra) = self.weak_rc_arc_layout(ty)? else {
            return Ok(None);
        };
        let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), ptr, 0);
        let p64 = self.b.cast(CastOp::Bitcast, Type::I64, inner_ptr);
        let max64 = self.b.iconst(Type::I64, u64::MAX as u128);
        let is_dang = self.b.icmp(IntCC::Eq, p64, max64);
        let inc_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(is_dang, done_bb, &[], inc_bb, &[]);
        self.b.switch_to_block(inc_bb);
        let weak_ptr = self.ptr_add(inner_ptr, ra.weak_off);
        let one64 = self.b.iconst(Type::I64, 1);
        if ra.is_atomic {
            let _ = self.b.atomic_rmw(RmwOp::Add, AtomicOrdering::Relaxed, weak_ptr, one64);
        } else {
            let cur = self.b.load(Type::I64, MemFlags::aligned(8), weak_ptr, 0);
            let next = self.b.binary(BinaryOp::Iadd, cur, one64);
            self.b.store(MemFlags::aligned(8), next, weak_ptr, 0);
        }
        self.b.jump(done_bb, &[]);
        self.b.switch_to_block(done_bb);
        if let Some(meta) = self.load_rc_arc_meta(ptr, &ra) {
            return Ok(Some(V::Pair(inner_ptr, meta)));
        }
        Ok(Some(V::Scalar(inner_ptr)))
    }

    #[inline(never)]
    fn try_drop_weak(&mut self, addr: Value, ty: Ty) -> R<bool> {
        let Some(ra) = self.weak_rc_arc_layout(ty)? else {
            return Ok(false);
        };
        let inner_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
        let len_opt = if ra.slice_elem_ty.is_some() {
            Some(self.b.load(Type::I64, MemFlags::aligned(8), addr, 8))
        } else {
            None
        };
        let vtable_opt = if ra.is_dyn {
            Some(self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 8))
        } else {
            None
        };
        let p64 = self.b.cast(CastOp::Bitcast, Type::I64, inner_ptr);
        let max64 = self.b.iconst(Type::I64, u64::MAX as u128);
        let one64 = self.b.iconst(Type::I64, 1);
        let is_dang = self.b.icmp(IntCC::Eq, p64, max64);
        let dec_bb = self.b.create_block();
        let free_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(is_dang, done_bb, &[], dec_bb, &[]);
        self.b.switch_to_block(dec_bb);
        let weak_ptr = self.ptr_add(inner_ptr, ra.weak_off);
        let old_weak = if ra.is_atomic {
            self.b.atomic_rmw(RmwOp::Sub, AtomicOrdering::AcqRel, weak_ptr, one64)
        } else {
            let cur = self.b.load(Type::I64, MemFlags::aligned(8), weak_ptr, 0);
            let dec = self.b.binary(BinaryOp::Isub, cur, one64);
            self.b.store(MemFlags::aligned(8), dec, weak_ptr, 0);
            cur
        };
        let is_last_weak = self.b.icmp(IntCC::Eq, old_weak, one64);
        self.b.brif(is_last_weak, free_bb, &[], done_bb, &[]);
        self.b.switch_to_block(free_bb);
        if let Some(vtable) = vtable_opt {
            if !ra.is_system
                && let Some(dealloc_fn) = self.alloc_import("__rust_dealloc")
            {
                let (_, data_off, align) = self.emit_rc_arc_dyn_data_ptr(inner_ptr, vtable);
                let data_size = self.b.load(Type::I64, MemFlags::aligned(8), vtable, 8);
                let eight = self.b.iconst(Type::I64, 8);
                let gt8 = self.b.icmp(IntCC::Ugt, align, eight);
                let inner_align = self.b.select(gt8, align, eight);
                let iam1 = self.b.binary(BinaryOp::Isub, inner_align, one64);
                let neg1 = self.b.iconst(Type::I64, u64::MAX as u128);
                let imask = self.b.binary(BinaryOp::Bxor, iam1, neg1);
                let raw_sz = self.b.binary(BinaryOp::Iadd, data_off, data_size);
                let up_sz = self.b.binary(BinaryOp::Iadd, raw_sz, iam1);
                let alloc_sz = self.b.binary(BinaryOp::Band, up_sz, imask);
                self.b.call(dealloc_fn, &[inner_ptr, alloc_sz, inner_align], &[]);
            }
        } else if ra.slice_elem_ty.is_some() || ra.fixed_size > 0 {
            if ra.is_system {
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
                let len_v = len_opt.unwrap_or_else(|| self.b.iconst(Type::I64, 0));
                let sz = self.emit_rc_arc_alloc_size(&ra, len_v)?;
                let al = self.b.iconst(Type::I64, ra.inner_align.max(1) as u128);
                self.b.call(dealloc_fn, &[inner_ptr, sz, al], &[]);
            }
        }
        self.b.jump(done_bb, &[]);
        self.b.switch_to_block(done_bb);
        Ok(true)
    }

    #[inline(never)]
    fn try_drop_vec_deque_drain(&mut self, addr: Value, ty: Ty, state: &mut DropState) -> R<bool> {
        let Some((dq_off, dq_nn_ty)) = self.field_offset_by_name(ty, "deque")? else {
            return Ok(false);
        };
        let Some((dl_off, _)) = self.field_offset_by_name(ty, "drain_len")? else {
            return Ok(false);
        };
        let Some((idx_off, _)) = self.field_offset_by_name(ty, "idx")? else {
            return Ok(false);
        };
        let Some((tl_off, _)) = self.field_offset_by_name(ty, "tail_len")? else {
            return Ok(false);
        };
        let Some((rem_off, _)) = self.field_offset_by_name(ty, "remaining")? else {
            return Ok(false);
        };
        if self.world.tys.kind(dq_nn_ty) != K::Adt || self.world.tys.args_of(dq_nn_ty).is_empty() {
            return Ok(false);
        }
        let dq_ty = self.world.tys.arg(dq_nn_ty, 0);
        let Some((head_off, len_off, ptr_off, cap_off, elem_ty)) = self.vec_deque_field_offsets(dq_ty)? else {
            return Ok(false);
        };
        let elem_lay = self.lay(elem_ty)?;
        let dq_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, dq_off as i32);
        let drain_start = self.b.load(Type::I64, MemFlags::aligned(8), dq_ptr, len_off as i32);
        let drain_len = self.b.load(Type::I64, MemFlags::aligned(8), addr, dl_off as i32);
        let idx0 = self.b.load(Type::I64, MemFlags::aligned(8), addr, idx_off as i32);
        let tail_len = self.b.load(Type::I64, MemFlags::aligned(8), addr, tl_off as i32);
        let new_len = self.b.binary(BinaryOp::Iadd, drain_start, tail_len);
        let rem0 = self.b.load(Type::I64, MemFlags::aligned(8), addr, rem_off as i32);
        let head = self.b.load(Type::I64, MemFlags::aligned(8), dq_ptr, head_off as i32);
        let cap = self.b.load(Type::I64, MemFlags::aligned(8), dq_ptr, cap_off as i32);
        let buf = self.b.load(Type::Ptr, MemFlags::aligned(8), dq_ptr, ptr_off as i32);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);

        if self.needs_drop(elem_ty)? {
            let iv = self.b.declare_var(Type::I64);
            let rv = self.b.declare_var(Type::I64);
            self.b.def_var(iv, idx0);
            self.b.def_var(rv, rem0);
            let hdr = self.b.create_block();
            let body = self.b.create_block();
            let after_d = self.b.create_block();
            self.b.jump(hdr, &[]);
            self.b.switch_to_block(hdr);
            let r = self.b.use_var(rv);
            let more = self.b.icmp(IntCC::Ne, r, zero64);
            self.b.brif(more, body, &[], after_d, &[]);
            self.b.switch_to_block(body);
            let cur_i = self.b.use_var(iv);
            let ep = if elem_lay.size == 0 {
                buf
            } else {
                let sum = self.b.binary(BinaryOp::Iadd, head, cur_i);
                let wraps = self.b.icmp(IntCC::Uge, sum, cap);
                let wrapped = self.b.binary(BinaryOp::Isub, sum, cap);
                let phys = self.b.select(wraps, wrapped, sum);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let off = self.b.binary(BinaryOp::Imul, phys, es);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                self.b.binary(BinaryOp::Iadd, buf, off_p)
            };
            state.depth += 1;
            self.drop_glue_depth(ep, elem_ty, state)?;
            state.depth -= 1;
            if !self.dead() {
                let ni = self.b.binary(BinaryOp::Iadd, cur_i, one64);
                let nr = self.b.binary(BinaryOp::Isub, r, one64);
                self.b.def_var(iv, ni);
                self.b.def_var(rv, nr);
                self.b.jump(hdr, &[]);
            }
            self.b.switch_to_block(after_d);
        }

        let is_prefix = self.b.icmp(IntCC::Eq, drain_start, zero64);
        let pref_bb = self.b.create_block();
        let mid_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(is_prefix, pref_bb, &[], mid_bb, &[]);

        self.b.switch_to_block(pref_bb);
        let has_cap = self.b.icmp(IntCC::Ne, cap, zero64);
        let h_sum = self.b.binary(BinaryOp::Iadd, head, drain_len);
        let h_wraps = self.b.icmp(IntCC::Uge, h_sum, cap);
        let h_wrapped = self.b.binary(BinaryOp::Isub, h_sum, cap);
        let h_adv = self.b.select(h_wraps, h_wrapped, h_sum);
        let h_new = self.b.select(has_cap, h_adv, zero64);
        self.b.store(MemFlags::aligned(8), h_new, dq_ptr, head_off as i32);
        self.b.store(MemFlags::aligned(8), new_len, dq_ptr, len_off as i32);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(mid_bb);
        let tail_cnt = self.b.binary(BinaryOp::Isub, new_len, drain_start);
        if elem_lay.size > 0 {
            let k_var = self.b.declare_var(Type::I64);
            self.b.def_var(k_var, zero64);
            let mhdr = self.b.create_block();
            let mbody = self.b.create_block();
            let mdone = self.b.create_block();
            self.b.jump(mhdr, &[]);
            self.b.switch_to_block(mhdr);
            let k = self.b.use_var(k_var);
            let more = self.b.icmp(IntCC::Ult, k, tail_cnt);
            self.b.brif(more, mbody, &[], mdone, &[]);
            self.b.switch_to_block(mbody);
            let d_log = self.b.binary(BinaryOp::Iadd, drain_start, k);
            let s_log = self.b.binary(BinaryOp::Iadd, d_log, drain_len);
            let d_sum = self.b.binary(BinaryOp::Iadd, head, d_log);
            let d_w = self.b.icmp(IntCC::Uge, d_sum, cap);
            let d_wr = self.b.binary(BinaryOp::Isub, d_sum, cap);
            let d_ph = self.b.select(d_w, d_wr, d_sum);
            let s_sum = self.b.binary(BinaryOp::Iadd, head, s_log);
            let s_w = self.b.icmp(IntCC::Uge, s_sum, cap);
            let s_wr = self.b.binary(BinaryOp::Isub, s_sum, cap);
            let s_ph = self.b.select(s_w, s_wr, s_sum);
            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
            let d_off = self.b.binary(BinaryOp::Imul, d_ph, es);
            let s_off = self.b.binary(BinaryOp::Imul, s_ph, es);
            let d_op = self.b.cast(CastOp::Bitcast, Type::Ptr, d_off);
            let s_op = self.b.cast(CastOp::Bitcast, Type::Ptr, s_off);
            let dst_p = self.b.binary(BinaryOp::Iadd, buf, d_op);
            let src_p = self.b.binary(BinaryOp::Iadd, buf, s_op);
            self.b.memcpy(dst_p, src_p, es);
            let nk = self.b.binary(BinaryOp::Iadd, k, one64);
            self.b.def_var(k_var, nk);
            self.b.jump(mhdr, &[]);
            self.b.switch_to_block(mdone);
        }
        self.b.store(MemFlags::aligned(8), new_len, dq_ptr, len_off as i32);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        Ok(true)
    }

    pub(super) fn hash_map_iter_layout(&mut self, ty: Ty) -> R<Option<HashMapRawIterLayout>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let p = self.world.path_small(adt);
        let (kind, map_iter_ty, base_off) = match p.as_str() {
            "std::collections::hash::map::Iter" => (HashMapIterKind::MapIter, ty, 0u64),
            "std::collections::hash::map::IterMut" => (HashMapIterKind::MapIterMut, ty, 0u64),
            "std::collections::hash::map::Keys" => {
                let Some((io, it)) = self.field_offset_by_name(ty, "inner")? else {
                    return Ok(None);
                };
                (HashMapIterKind::MapKeys, it, io)
            }
            "std::collections::hash::map::Values" => {
                let Some((io, it)) = self.field_offset_by_name(ty, "inner")? else {
                    return Ok(None);
                };
                (HashMapIterKind::MapValues, it, io)
            }
            "std::collections::hash::map::ValuesMut" => {
                let Some((io, it)) = self.field_offset_by_name(ty, "inner")? else {
                    return Ok(None);
                };
                (HashMapIterKind::MapValuesMut, it, io)
            }
            "std::collections::hash::map::Drain" => (HashMapIterKind::MapDrain, ty, 0u64),
            "std::collections::hash::map::IntoIter" => (HashMapIterKind::MapIntoIter, ty, 0u64),
            "std::collections::hash::set::Iter" => (HashMapIterKind::SetIter, ty, 0u64),
            "std::collections::hash::set::IntoIter" => (HashMapIterKind::SetIntoIter, ty, 0u64),
            _ => return Ok(None),
        };
        let (raw_iter_off, raw_iter_ty, alloc_off) = match kind {
            HashMapIterKind::SetIter => {
                let Some((b_off, hb_set_iter_ty)) = self.field_offset_by_name(map_iter_ty, "base")? else {
                    return Ok(None);
                };
                let Some((k_off, hb_keys_ty)) = self.field_offset_by_name(hb_set_iter_ty, "iter")? else {
                    return Ok(None);
                };
                let Some((mi_off, hb_map_iter_ty)) = self.field_offset_by_name(hb_keys_ty, "inner")? else {
                    return Ok(None);
                };
                let Some((ri_off, ri_ty)) = self.field_offset_by_name(hb_map_iter_ty, "inner")? else {
                    return Ok(None);
                };
                (base_off + b_off + k_off + mi_off + ri_off, ri_ty, None)
            }
            HashMapIterKind::SetIntoIter => {
                let Some((b_off, hb_set_ii_ty)) = self.field_offset_by_name(map_iter_ty, "base")? else {
                    return Ok(None);
                };
                let Some((mi_off, hb_map_ii_ty)) = self.field_offset_by_name(hb_set_ii_ty, "iter")? else {
                    return Ok(None);
                };
                let Some((rii_off, rii_ty)) = self.field_offset_by_name(hb_map_ii_ty, "inner")? else {
                    return Ok(None);
                };
                let Some((it_rel, ri_ty)) = self.field_offset_by_name(rii_ty, "iter")? else {
                    return Ok(None);
                };
                let Some((al_rel, al_ty)) = self.field_offset_by_name(rii_ty, "allocation")? else {
                    return Ok(None);
                };
                let rii_base = base_off + b_off + mi_off + rii_off;
                (rii_base + it_rel, ri_ty, Some((rii_base + al_rel, al_ty)))
            }
            HashMapIterKind::MapIntoIter => {
                let Some((b_off, hb_map_ii_ty)) = self.field_offset_by_name(map_iter_ty, "base")? else {
                    return Ok(None);
                };
                let Some((rii_off, rii_ty)) = self.field_offset_by_name(hb_map_ii_ty, "inner")? else {
                    return Ok(None);
                };
                let Some((it_rel, ri_ty)) = self.field_offset_by_name(rii_ty, "iter")? else {
                    return Ok(None);
                };
                let Some((al_rel, al_ty)) = self.field_offset_by_name(rii_ty, "allocation")? else {
                    return Ok(None);
                };
                let rii_base = base_off + b_off + rii_off;
                (rii_base + it_rel, ri_ty, Some((rii_base + al_rel, al_ty)))
            }
            _ => {
                let Some((hb_off, hb_iter_ty)) = self.field_offset_by_name(map_iter_ty, "base")? else {
                    return Ok(None);
                };
                let Some((ri_off0, raw_iter_or_drain_ty)) = self.field_offset_by_name(hb_iter_ty, "inner")? else {
                    return Ok(None);
                };
                let (ri_off, ri_ty) = if kind == HashMapIterKind::MapDrain {
                    let Some((it_rel, it_ty)) = self.field_offset_by_name(raw_iter_or_drain_ty, "iter")? else {
                        return Ok(None);
                    };
                    (ri_off0 + it_rel, it_ty)
                } else {
                    (ri_off0, raw_iter_or_drain_ty)
                };
                (base_off + hb_off + ri_off, ri_ty, None)
            }
        };
        let Some((rir_off, raw_range_ty)) = self.field_offset_by_name(raw_iter_ty, "iter")? else {
            return Ok(None);
        };
        let Some((items_rel, _)) = self.field_offset_by_name(raw_iter_ty, "items")? else {
            return Ok(None);
        };
        let Some((cg_rel, cg_ty)) = self.field_offset_by_name(raw_range_ty, "current_group")? else {
            return Ok(None);
        };
        let Some((data_rel, _)) = self.field_offset_by_name(raw_range_ty, "data")? else {
            return Ok(None);
        };
        let Some((nc_rel, _)) = self.field_offset_by_name(raw_range_ty, "next_ctrl")? else {
            return Ok(None);
        };
        let Some((end_rel, _)) = self.field_offset_by_name(raw_range_ty, "end")? else {
            return Ok(None);
        };
        let cg_lay = self.lay(cg_ty)?;
        if cg_lay.size != 2 && cg_lay.size != 8 {
            return Ok(None);
        }
        let kv_ty = self.world.tys.arg(raw_iter_ty, 0);
        if self.world.tys.kind(kv_ty) != K::Tuple {
            return Ok(None);
        }
        let (kv_lay, kv_ftys) = self.field_layout(kv_ty, NONE)?;
        if kv_ftys.len() != 2 {
            return Ok(None);
        }
        let k_ty = kv_ftys[0];
        let v_ty = kv_ftys[1];
        let rir_base = raw_iter_off + rir_off;
        Ok(Some(HashMapRawIterLayout {
            kind,
            k_ty,
            v_ty,
            k_off: kv_lay.offsets[0],
            v_off: kv_lay.offsets[1],
            kv_size: kv_lay.size,
            current_group_off: rir_base + cg_rel,
            current_group_size: cg_lay.size,
            data_off: rir_base + data_rel,
            next_ctrl_off: rir_base + nc_rel,
            end_off: rir_base + end_rel,
            items_off: raw_iter_off + items_rel,
            alloc_off,
        }))
    }

    pub(super) fn hash_map_iter_item_ty(&mut self, il: &HashMapRawIterLayout) -> Ty {
        match il.kind {
            HashMapIterKind::MapIter => {
                let kr = self.world.tys.reference(il.k_ty, false);
                let vr = self.world.tys.reference(il.v_ty, false);
                self.world.tys.tuple(&[kr, vr])
            }
            HashMapIterKind::MapIterMut => {
                let kr = self.world.tys.reference(il.k_ty, false);
                let vr = self.world.tys.reference(il.v_ty, true);
                self.world.tys.tuple(&[kr, vr])
            }
            HashMapIterKind::MapKeys | HashMapIterKind::SetIter => self.world.tys.reference(il.k_ty, false),
            HashMapIterKind::MapValues => self.world.tys.reference(il.v_ty, false),
            HashMapIterKind::MapValuesMut => self.world.tys.reference(il.v_ty, true),
            HashMapIterKind::MapDrain | HashMapIterKind::MapIntoIter => self.world.tys.tuple(&[il.k_ty, il.v_ty]),
            HashMapIterKind::SetIntoIter => il.k_ty,
        }
    }

    fn emit_build_ctrl_bitmask(&mut self, ctrl_ptr: Value, limit: Value, cg_size: u64) -> Value {
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let zero8 = self.b.iconst(Type::I8, 0);
        let mask80 = self.b.iconst(Type::I8, 0x80);
        let mask_var = self.b.declare_var(Type::I64);
        let k_var = self.b.declare_var(Type::I64);
        self.b.def_var(mask_var, zero64);
        self.b.def_var(k_var, zero64);
        let hdr = self.b.create_block();
        let body = self.b.create_block();
        let set_bb = self.b.create_block();
        let step = self.b.create_block();
        let done = self.b.create_block();
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(hdr);
        let k = self.b.use_var(k_var);
        let more = self.b.icmp(IntCC::Ult, k, limit);
        self.b.brif(more, body, &[], done, &[]);
        self.b.switch_to_block(body);
        let kp = self.b.cast(CastOp::Bitcast, Type::Ptr, k);
        let bp = self.b.binary(BinaryOp::Iadd, ctrl_ptr, kp);
        let b = self.b.load(Type::I8, MemFlags::aligned(1), bp, 0);
        let hi = self.b.binary(BinaryOp::Band, b, mask80);
        let is_full = self.b.icmp(IntCC::Eq, hi, zero8);
        self.b.brif(is_full, set_bb, &[], step, &[]);
        self.b.switch_to_block(set_bb);
        let cur_m = self.b.use_var(mask_var);
        let bit = if cg_size == 2 {
            self.b.binary(BinaryOp::Ishl, one64, k)
        } else {
            let three64 = self.b.iconst(Type::I64, 3);
            let sh = self.b.binary(BinaryOp::Ishl, k, three64);
            let byte_ff = self.b.iconst(Type::I64, 0x80);
            self.b.binary(BinaryOp::Ishl, byte_ff, sh)
        };
        let nm = self.b.binary(BinaryOp::Bor, cur_m, bit);
        self.b.def_var(mask_var, nm);
        self.b.jump(step, &[]);
        self.b.switch_to_block(step);
        let nk = self.b.binary(BinaryOp::Iadd, k, one64);
        self.b.def_var(k_var, nk);
        self.b.jump(hdr, &[]);
        self.b.switch_to_block(done);
        self.b.use_var(mask_var)
    }

    fn emit_hashmap_raw_iter_init(&mut self, map_ptr: Value, hm: &HashMapLayout, il: &HashMapRawIterLayout, ret_ty: Ty) -> R<Option<V>> {
        let lay = self.lay(ret_ty)?;
        let slot = self.slot(lay.size.max(1), lay.align)?;
        let zero8 = self.b.iconst(Type::I8, 0);
        let sz_v = self.b.iconst(Type::I64, lay.size.max(1) as u128);
        self.b.memset(slot, zero8, sz_v);
        let ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, hm.ctrl_off as i32);
        let mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.mask_off as i32);
        let items = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.items_off as i32);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let width: u64 = if il.current_group_size == 2 { 16 } else { 8 };
        let w_v = self.b.iconst(Type::I64, width as u128);
        let is_empty = self.b.icmp(IntCC::Eq, items, zero64);
        let empty_bb = self.b.create_block();
        let non_empty_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(is_empty, empty_bb, &[], non_empty_bb, &[]);

        self.b.switch_to_block(empty_bb);
        self.b.store(MemFlags::aligned(8), ctrl, slot, il.data_off as i32);
        self.b.store(MemFlags::aligned(8), ctrl, slot, il.next_ctrl_off as i32);
        self.b.store(MemFlags::aligned(8), ctrl, slot, il.end_off as i32);
        self.b.store(MemFlags::aligned(8), zero64, slot, il.items_off as i32);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(non_empty_bb);
        let buckets = self.b.binary(BinaryOp::Iadd, mask, one64);
        let lt_w = self.b.icmp(IntCC::Ult, buckets, w_v);
        let lim = self.b.select(lt_w, buckets, w_v);
        let cg_mask = self.emit_build_ctrl_bitmask(ctrl, lim, il.current_group_size);
        if il.current_group_size == 2 {
            let cg16 = self.b.cast(CastOp::Trunc, Type::I16, cg_mask);
            self.b.store(MemFlags::aligned(2), cg16, slot, il.current_group_off as i32);
        } else {
            self.b.store(MemFlags::aligned(8), cg_mask, slot, il.current_group_off as i32);
        }
        let w_p = self.b.cast(CastOp::Bitcast, Type::Ptr, w_v);
        let next_ctrl = self.b.binary(BinaryOp::Iadd, ctrl, w_p);
        let buckets_p = self.b.cast(CastOp::Bitcast, Type::Ptr, buckets);
        let end_ctrl = self.b.binary(BinaryOp::Iadd, ctrl, buckets_p);
        self.b.store(MemFlags::aligned(8), ctrl, slot, il.data_off as i32);
        self.b.store(MemFlags::aligned(8), next_ctrl, slot, il.next_ctrl_off as i32);
        self.b.store(MemFlags::aligned(8), end_ctrl, slot, il.end_off as i32);
        self.b.store(MemFlags::aligned(8), items, slot, il.items_off as i32);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        if let Some((alloc_off, alloc_opt_ty)) = il.alloc_off
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
            && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
            && let Some(&tup_ty) = self.world.tys.args_of(alloc_opt_ty).first()
            && self.world.tys.kind(tup_ty) == K::Tuple
            && self.world.tys.args_of(tup_ty).len() == 2
        {
            let alloc_dst = Place::Mem(self.ptr_add(slot, alloc_off), None);
            let has_alloc = self.b.icmp(IntCC::Ne, mask, zero64);
            let al_some = self.b.create_block();
            let al_none = self.b.create_block();
            let al_done = self.b.create_block();
            self.b.brif(has_alloc, al_some, &[], al_none, &[]);

            self.b.switch_to_block(al_none);
            let nv = self.construct(alloc_opt_ty, none_v, &[])?;
            self.store(alloc_dst, nv, alloc_opt_ty)?;
            self.b.jump(al_done, &[]);

            self.b.switch_to_block(al_some);
            let n = self.b.binary(BinaryOp::Iadd, mask, one64);
            let table_align = hm.kv_align.max(16);
            let (ctrl_off, alloc_size) = self.emit_raw_table_sizes(n, hm.kv_size, table_align);
            let ctrl_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, ctrl_off);
            let base_ptr = self.b.binary(BinaryOp::Isub, ctrl, ctrl_off_p);
            let (tup_lay, tup_ftys) = self.field_layout(tup_ty, NONE)?;
            let tslot = self.slot(tup_lay.size.max(1), tup_lay.align.max(1))?;
            let p_dst = self.ptr_add(tslot, tup_lay.offsets[0]);
            self.b.store(MemFlags::aligned(8), base_ptr, p_dst, 0);
            let lay_ty = tup_ftys[1];
            let l_dst = self.ptr_add(tslot, tup_lay.offsets[1]);
            let align_v = self.b.iconst(Type::I64, table_align as u128);
            if let Some((sz_off, _)) = self.field_offset_by_name(lay_ty, "size")?
                && let Some((al_off, _)) = self.field_offset_by_name(lay_ty, "align")?
            {
                self.b.store(MemFlags::aligned(8), alloc_size, l_dst, sz_off as i32);
                self.b.store(MemFlags::aligned(8), align_v, l_dst, al_off as i32);
            } else {
                self.b.store(MemFlags::aligned(8), alloc_size, l_dst, 0);
                self.b.store(MemFlags::aligned(8), align_v, l_dst, 8);
            }
            let tv = self.read(Place::Mem(tslot, None), tup_ty)?;
            let sv = self.construct(alloc_opt_ty, some_v, &[tv])?;
            self.store(alloc_dst, sv, alloc_opt_ty)?;
            self.b.jump(al_done, &[]);

            self.b.switch_to_block(al_done);
        }
        self.canonical_owned(slot, ret_ty).map(Some)
    }

    pub(super) fn emit_hashmap_raw_iter_next(
        &mut self,
        iter_addr: Value,
        il: &HashMapRawIterLayout,
        ret_ty: Ty,
        expr: u32,
    ) -> R<Option<V>> {
        let opt_def = self.world.tys.a(ret_ty);
        let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
            return Ok(None);
        };
        let Some(none_v) = self.adt_variant_by_name(opt_def, "None") else {
            return Ok(None);
        };
        let dest = self.dest(ret_ty)?;
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let width: u64 = if il.current_group_size == 2 { 16 } else { 8 };
        let w_v = self.b.iconst(Type::I64, width as u128);
        let items = self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, il.items_off as i32);
        let is_zero = self.b.icmp(IntCC::Eq, items, zero64);
        let none_bb = self.b.create_block();
        let active_bb = self.b.create_block();
        let loop_hdr = self.b.create_block();
        let advance_bb = self.b.create_block();
        let yield_bb = self.b.create_block();
        let join = self.b.create_block();
        self.b.brif(is_zero, none_bb, &[], active_bb, &[]);

        self.b.switch_to_block(active_bb);
        let cg_var = self.b.declare_var(Type::I64);
        let init_cg = if il.current_group_size == 2 {
            let v16 = self.b.load(Type::I16, MemFlags::aligned(2), iter_addr, il.current_group_off as i32);
            self.b.cast(CastOp::Zext, Type::I64, v16)
        } else {
            self.b.load(Type::I64, MemFlags::aligned(8), iter_addr, il.current_group_off as i32)
        };
        self.b.def_var(cg_var, init_cg);
        self.b.jump(loop_hdr, &[]);

        self.b.switch_to_block(loop_hdr);
        let cg = self.b.use_var(cg_var);
        let has_bit = self.b.icmp(IntCC::Ne, cg, zero64);
        self.b.brif(has_bit, yield_bb, &[], advance_bb, &[]);

        self.b.switch_to_block(advance_bb);
        let next_ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, il.next_ctrl_off as i32);
        let end_ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, il.end_off as i32);
        let at_end = self.b.icmp(IntCC::Uge, next_ctrl, end_ctrl);
        let load_grp_bb = self.b.create_block();
        self.b.brif(at_end, none_bb, &[], load_grp_bb, &[]);

        self.b.switch_to_block(load_grp_bb);
        let new_cg = self.emit_build_ctrl_bitmask(next_ctrl, w_v, il.current_group_size);
        if il.kind == HashMapIterKind::MapDrain {
            let empty_b = self.b.iconst(Type::I8, 0xff);
            self.b.memset(next_ctrl, empty_b, w_v);
        }
        let w_p = self.b.cast(CastOp::Bitcast, Type::Ptr, w_v);
        let next_ctrl2 = self.b.binary(BinaryOp::Iadd, next_ctrl, w_p);
        self.b.store(MemFlags::aligned(8), next_ctrl2, iter_addr, il.next_ctrl_off as i32);
        let cur_data = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, il.data_off as i32);
        if il.kv_size > 0 {
            let step_b = self.b.iconst(Type::Ptr, (width * il.kv_size) as u128);
            let next_data = self.b.binary(BinaryOp::Isub, cur_data, step_b);
            self.b.store(MemFlags::aligned(8), next_data, iter_addr, il.data_off as i32);
        }
        self.b.def_var(cg_var, new_cg);
        self.b.jump(loop_hdr, &[]);

        self.b.switch_to_block(yield_bb);
        let cg_y = self.b.use_var(cg_var);
        let bit_pos = self.b.unary(nanorust_ir::UnaryOp::Ctz, cg_y);
        let cg_m1 = self.b.binary(BinaryOp::Isub, cg_y, one64);
        let cg_rem = self.b.binary(BinaryOp::Band, cg_y, cg_m1);
        if il.current_group_size == 2 {
            let cg16 = self.b.cast(CastOp::Trunc, Type::I16, cg_rem);
            self.b.store(MemFlags::aligned(2), cg16, iter_addr, il.current_group_off as i32);
        } else {
            self.b.store(MemFlags::aligned(8), cg_rem, iter_addr, il.current_group_off as i32);
        }
        let next_items = self.b.binary(BinaryOp::Isub, items, one64);
        self.b.store(MemFlags::aligned(8), next_items, iter_addr, il.items_off as i32);
        let idx = if il.current_group_size == 2 {
            bit_pos
        } else {
            let three64 = self.b.iconst(Type::I64, 3);
            self.b.binary(BinaryOp::Ushr, bit_pos, three64)
        };
        let data_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), iter_addr, il.data_off as i32);
        let bptr = self.emit_bucket_ptr(data_ptr, idx, il.kv_size);
        let item_val = match il.kind {
            HashMapIterKind::MapIter | HashMapIterKind::MapIterMut => {
                let k_ptr = self.ptr_add(bptr, il.k_off);
                let v_ptr = self.ptr_add(bptr, il.v_off);
                V::Pair(k_ptr, v_ptr)
            }
            HashMapIterKind::MapKeys | HashMapIterKind::SetIter => V::Scalar(self.ptr_add(bptr, il.k_off)),
            HashMapIterKind::MapValues | HashMapIterKind::MapValuesMut => V::Scalar(self.ptr_add(bptr, il.v_off)),
            HashMapIterKind::MapDrain | HashMapIterKind::MapIntoIter => {
                let kv_ty = self.world.tys.tuple(&[il.k_ty, il.v_ty]);
                self.read(Place::Mem(bptr, None), kv_ty)?
            }
            HashMapIterKind::SetIntoIter => {
                let k_ptr = self.ptr_add(bptr, il.k_off);
                self.read(Place::Mem(k_ptr, None), il.k_ty)?
            }
        };
        let sv = self.construct(ret_ty, some_v, &[item_val])?;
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
        let _ = expr;
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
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
        if self.world.tys.kind(scope_ty) != K::Adt || self.world.path_small(self.world.tys.a(scope_ty)) != "std::thread::scoped::Scope" {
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
        if self.world.tys.kind(f_ty) == K::Adt
            && self.world.lang_def("owned_box") == Some(self.world.tys.a(f_ty))
            && let Some(&inner) = self.world.tys.args_of(f_ty).first()
            && self.world.tys.kind(inner) == K::Dyn
        {
            let send = self.world.ext.lang.get("send").copied();
            let preds = self.world.dyn_preds_of(self.world.tys.a(inner));
            if !preds.is_some_and(|p| p.iter().any(|(kind, hash, _, _)| *kind == 0 && Some(*hash) == send)) {
                return Err(crate::Error::Type("boxed thread callback requires Send".into(), expr));
            }
            if let Some((crate::world::ClosureKind::FnOnce, inputs, output)) = self.world.dyn_fn_sig(self.world.tys.a(inner)) {
                if !inputs.is_empty() {
                    return Err(crate::Error::Type("thread callback must accept no arguments".into(), expr));
                }
                let output = self.sub(output);
                if let Some(&expected) = self.world.tys.args_of(handle_ty).last()
                    && expected != output
                {
                    let expected = self.world.ty_name(expected);
                    let found = self.world.ty_name(output);
                    return Err(crate::Error::Type(
                        format!("mismatched types: expected {expected}, found {found}"),
                        expr,
                    ));
                }
            }
        }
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

        let mut th = 0xcbf29ce484222325u64;
        for &b in self.world.ty_name(f_ty).as_bytes() {
            th ^= b as u64;
            th = th.wrapping_mul(0x100000001b3);
        }
        let thunk_name = format!("__nr_thread_entry_{}_{}_{:016x}", self.t.def, expr, th);
        let tsig = Signature {
            params: vec![AbiParam::new(Type::Ptr)],
            returns: vec![AbiParam::new(Type::Ptr)],
            call_conv: CallConv::C,
            variadic: None,
        };
        let thunk_id = self
            .ctx
            .get_or_declare_func(self.module, &thunk_name, tsig.clone(), Linkage::Local, Visibility::Default);
        if self.module.funcs[thunk_id].body.is_none() {
            let saved_b = std::mem::replace(&mut self.b, FunctionBuilder::new(&tsig));
            let saved_scopes = std::mem::take(&mut self.scopes);
            let saved_temps = std::mem::take(&mut self.temps);
            let saved_chain = std::mem::take(&mut self.chain_cache);
            let saved_pad = std::mem::take(&mut self.pad_cache);
            let saved_resume = self.resume_chain.take();
            let saved_cached = std::mem::replace(&mut self.cached_scope_pad, (u32::MAX, 0, None));

            let built = (|| -> R<bool> {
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
                if let Some(res_val) = caught {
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
                    Ok(true)
                } else {
                    Ok(false)
                }
            })();

            let finished_b = std::mem::replace(&mut self.b, saved_b);
            self.scopes = saved_scopes;
            self.temps = saved_temps;
            self.chain_cache = saved_chain;
            self.pad_cache = saved_pad;
            self.resume_chain = saved_resume;
            self.cached_scope_pad = saved_cached;

            if built? {
                self.module.funcs[thunk_id].body = Some(finished_b.finish());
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

    fn lower_atomic_try_update(
        &mut self,
        addr: Value,
        elem_ty: Ty,
        ir_ty: Type,
        values: &[(V, Ty)],
        ret_ty: Ty,
        expr: u32,
    ) -> R<Option<V>> {
        let (failure, ordering) = values[2];
        if self.world.tys.kind(ret_ty) != K::Adt
            || self.world.prelude_def("Result", true) != Some(self.world.tys.a(ret_ty))
            || self.world.tys.args_of(ret_ty) != [elem_ty, elem_ty]
            || self.world.tys.kind(ordering) != K::Adt
            || values[1].1 != ordering
        {
            return Ok(None);
        }
        let result = self.world.tys.a(ret_ty);
        let ord = self.world.tys.a(ordering);
        let Some(opt) = self.world.prelude_def("Option", true) else {
            return Ok(None);
        };
        let opt_ty = self.world.tys.adt(opt, &[elem_ty]);
        let (Some(ok), Some(err), Some(some), Some(release), Some(acq_rel)) = (
            self.adt_variant_by_name(result, "Ok"),
            self.adt_variant_by_name(result, "Err"),
            self.adt_variant_by_name(opt, "Some"),
            self.adt_variant_by_name(ord, "Release"),
            self.adt_variant_by_name(ord, "AcqRel"),
        ) else {
            return Ok(None);
        };
        let Some((env, cb_ty)) = self.std_callback(values[3], expr)? else {
            return Ok(None);
        };
        let drop_env = self.needs_drop(values[3].1)?;
        if drop_env {
            self.temps.push(super::Owned::Temp { addr: env, ty: cb_ty });
        }
        let order = self.spill(failure, ordering)?;
        for variant in [release, acq_rel] {
            if let Some(invalid) = self.variant_test(order, ordering, variant)? {
                let panic = self.b.create_block();
                let valid = self.b.create_block();
                self.b.brif(invalid, panic, &[], valid, &[]);
                self.b.switch_to_block(panic);
                self.emit_panic_msg(None, "invalid atomic load ordering", expr)?;
                self.b.switch_to_block(valid);
            }
        }
        let dest = self.dest(ret_ty)?;
        let retry = self.b.create_block();
        let current = self.b.append_block_param(retry, ir_ty);
        let update = self.b.create_block();
        let success = self.b.create_block();
        let cancel = self.b.create_block();
        let done = self.b.create_block();
        let first = self.b.atomic_load(ir_ty, AtomicOrdering::SeqCst, addr);
        self.b.jump(retry, &[first]);
        self.b.switch_to_block(retry);
        let proposed = self.call_callable_val(V::Mem(env), cb_ty, &[(V::Scalar(current), elem_ty)], opt_ty, expr)?;
        if drop_env {
            self.release_held(&[env]);
        }
        if self.dead() {
            return Ok(Some(V::Zst));
        }
        let choice = self.spill(proposed, opt_ty)?;
        if let Some(test) = self.variant_test(choice, opt_ty, some)? {
            self.b.brif(test, update, &[], cancel, &[]);
        } else {
            self.b.jump(update, &[]);
        }
        self.b.switch_to_block(update);
        let field = self.project_field_any(choice, opt_ty, some, 0, expr)?;
        let value = self.read(field, elem_ty)?;
        let new = self.scalar(value, elem_ty)?;
        let (prev, matched) = self
            .b
            .atomic_cas(AtomicOrdering::SeqCst, AtomicOrdering::SeqCst, addr, current, new);
        self.b.brif(matched, success, &[], retry, &[prev]);
        for (block, variant) in [(success, ok), (cancel, err)] {
            self.b.switch_to_block(block);
            let value = self.construct(ret_ty, variant, &[V::Scalar(current)])?;
            if let Some(d) = dest {
                self.store(d, value, ret_ty)?;
            }
            self.b.jump(done, &[]);
        }
        self.b.switch_to_block(done);
        if drop_env {
            let pad = self.cleanup_pad()?;
            self.drop_glue(env, cb_ty, pad)?;
        }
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

    fn emit_futex_syscall(&mut self, addr: Value, op: u128, val: Value, timeout: Value) -> Value {
        let sys_futex: u128 = if cfg!(target_arch = "aarch64") { 98 } else { 202 };
        let decl_sig = Signature {
            params: vec![AbiParam::new(Type::I64)],
            returns: vec![AbiParam::new(Type::I64)],
            call_conv: CallConv::C,
            variadic: Some(1),
        };
        let call_sig = Signature {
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
            .get_or_declare_func(self.module, "syscall", decl_sig, Linkage::Import, Visibility::Default);
        let sig_id = self.module.add_sig(call_sig);
        let callee_ptr = self.b.func_addr(syscall_fn);
        let nr = self.b.iconst(Type::I64, sys_futex);
        let op_v = self.b.iconst(Type::I32, op);
        self.b
            .call_indirect(sig_id, callee_ptr, &[nr, addr, op_v, val, timeout], &[Type::I64])[0]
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

    pub(super) fn try_lower_hashmap_index(
        &mut self,
        place: Place,
        base_ty: Ty,
        index: V,
        index_ty: Ty,
        output: Ty,
        expr: u32,
    ) -> R<Option<Place>> {
        let Some(hm) = self.hash_map_layout(base_ty)? else {
            return Ok(None);
        };
        if output != hm.v_ty {
            return Ok(None);
        }
        let map_ptr = self.place_addr(place, base_ty, expr)?;
        let hb_addr = self.ptr_add(map_ptr, hm.hb_off);
        let Some(hash) = self.emit_compute_hash(hb_addr, hm.s_ty, index, index_ty, expr)? else {
            return Ok(None);
        };
        let ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, hm.ctrl_off as i32);
        let mask = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, hm.mask_off as i32);
        let Some((found, _, bptr)) = self.emit_probe_find(ctrl, mask, hash, &hm, index, index_ty, expr)? else {
            return Ok(None);
        };
        let hit_bb = self.b.create_block();
        let miss_bb = self.b.create_block();
        self.b.brif(found, hit_bb, &[], miss_bb, &[]);
        self.b.switch_to_block(miss_bb);
        self.b.set_cold(miss_bb);
        self.emit_panic_msg(None, "no entry found for key", expr)?;
        self.b.switch_to_block(hit_bb);
        let vptr = self.ptr_add(bptr, hm.v_off);
        Ok(Some(Place::Mem(vptr, None)))
    }

    #[allow(clippy::type_complexity)]
    pub(super) fn extract_as_bytes_arg(&mut self, (val, ty): (V, Ty), expr: u32) -> R<Option<(Value, Value, Option<(Value, Ty)>)>> {
        if self.world.tys.kind(ty).is_ref() {
            let mut cur_val = val;
            let mut cur_ty = ty;
            while self.world.tys.kind(cur_ty).is_ref() && self.world.tys.kind(self.world.tys.inner(cur_ty)).is_ref() {
                let p = self.scalar(cur_val, cur_ty)?;
                cur_ty = self.world.tys.inner(cur_ty);
                cur_val = self.read(Place::Mem(p, None), cur_ty)?;
            }
            let inner = self.world.tys.inner(cur_ty);
            if let Some((p, l, elem)) = self.extract_slice_pair(cur_val, cur_ty, inner)?
                && elem == Tys::U8
            {
                return Ok(Some((p, l, None)));
            }
            return Ok(None);
        }
        let sp = self.spill(val, ty)?;
        let sa = self.place_addr(sp, ty, expr)?;
        let rty = self.world.tys.reference(ty, false);
        if let Some((p, l, elem)) = self.extract_slice_pair(V::Scalar(sa), rty, ty)?
            && elem == Tys::U8
        {
            let drop_info = if self.needs_drop(ty)? { Some((sa, ty)) } else { None };
            return Ok(Some((p, l, drop_info)));
        }
        Ok(None)
    }

    pub(super) fn drop_temp_arg(&mut self, info: Option<(Value, Ty)>) -> R<()> {
        if let Some((addr, ty)) = info
            && !self.dead()
        {
            let pad = self.cleanup_pad()?;
            self.drop_glue(addr, ty, pad)?;
        }
        Ok(())
    }

    pub(super) fn call_std_non_generic_fn(&mut self, fn_def: u32, args: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let mut mono_args = None;
        if self.world.ext_mono(fn_def, Tys::UNIT).is_some() {
            mono_args = Some(Tys::UNIT);
        } else {
            let r1 = self.world.tys.tuple(&[Tys::REGION]);
            if self.world.ext_mono(fn_def, r1).is_some() {
                mono_args = Some(r1);
            } else {
                let r2 = self.world.tys.tuple(&[Tys::REGION, Tys::REGION]);
                if self.world.ext_mono(fn_def, r2).is_some() {
                    mono_args = Some(r2);
                }
            }
        }
        let Some(margs) = mono_args else {
            return Ok(None);
        };
        let abi = self.abi_for(fn_def, margs, expr)?;
        self.call_args(&abi, args, ret_ty).map(Some)
    }

    fn fs_path_arg(&mut self, (mut value, mut ty): (V, Ty), path_ty: Ty, expr: u32) -> R<Option<FsPathArg>> {
        let mut drop = None;
        if !self.world.tys.kind(ty).is_ref() {
            let place = self.spill(value, ty)?;
            let ptr = self.place_addr(place, ty, expr)?;
            drop = self.needs_drop(ty)?.then_some((ptr, ty));
            value = V::Scalar(ptr);
            ty = self.world.tys.reference(ty, false);
        }
        while self.world.tys.kind(self.world.tys.inner(ty)).is_ref() {
            let ptr = self.scalar(value, ty)?;
            ty = self.world.tys.inner(ty);
            value = self.read(Place::Mem(ptr, None), ty)?;
        }
        let inner = self.world.tys.inner(ty);
        if inner == Tys::STR
            || (self.world.tys.kind(inner) == K::Adt
                && matches!(
                    self.world.path_small(self.world.tys.a(inner)).as_str(),
                    "std::path::Path"
                        | "std::path::PathBuf"
                        | "std::ffi::os_str::OsStr"
                        | "std::ffi::os_str::OsString"
                        | "alloc::string::String"
                ))
        {
            return Ok(self
                .extract_slice_pair(value, ty, inner)?
                .map(|(ptr, len, _)| (V::Pair(ptr, len), drop)));
        }
        let Some(method) = self
            .world
            .path_def("core::convert::AsRef")
            .and_then(|tr| self.world.trait_method(tr, "as_ref"))
        else {
            return Ok(None);
        };
        let Some((implementation, args)) = self.world.resolve_trait_call(method, &[inner, path_ty]) else {
            return Ok(None);
        };
        let args = self.world.tys.tuple(&args);
        if self.world.ext.def_src.contains_key(&implementation) && self.world.ext_mono(implementation, args).is_none() {
            return Ok(None);
        }
        let abi = self.abi_for(implementation, args, expr)?;
        let path_ref = self.world.tys.reference(path_ty, false);
        let path = self.call_args(&abi, &[(value, ty)], path_ref)?;
        Ok(Some((path, drop)))
    }

    fn try_lower_std_fs_path_env_call(&mut self, def: u32, name: &str, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let path = self.world.path_small(def);
        if name == "new"
            && values.len() == 1
            && self.world.tys.kind(ret_ty).is_ref()
            && self.world.tys.kind(self.world.tys.inner(ret_ty)) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(self.world.tys.inner(ret_ty))).as_str(),
                "std::path::Path" | "std::ffi::os_str::OsStr"
            )
            && self.world.tys.kind(values[0].1).is_ref()
            && let Some((p, l, _)) = self.extract_as_bytes_arg(values[0], expr)?
        {
            return Ok(Some(V::Pair(p, l)));
        }
        if name == "other"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(ret_ty)).as_str(),
                "core::io::error::Error" | "alloc::io::error::Error" | "std::io::error::Error"
            )
        {
            let (_, kind) = self.io_error_kind("Other", expr)?;
            return self.custom_io_error(kind, values[0], expr).map(Some);
        }
        let path_adt = self.world.path_def("std::path::Path");

        if matches!(path.as_str(), "std::fs::read" | "std::fs::read_to_string")
            && values.len() == 1
            && let Some(p_adt) = path_adt
            && let Some(oo_adt) = self.world.path_def("std::fs::OpenOptions")
            && let Some(file_adt) = self.world.path_def("std::fs::File")
            && let Some(read_trait) = self.world.path_def("std::io::Read")
            && let Some(res_def) = self.world.prelude_def("Result", true)
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.tys.a(ret_ty) == res_def
            && self.world.tys.args_of(ret_ty).len() == 2
            && let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok")
            && let Some(err_v) = self.adt_variant_by_name(res_def, "Err")
            && let Some((pp, pl, drop_p)) = self.extract_as_bytes_arg(values[0], expr)?
        {
            let is_str = path == "std::fs::read_to_string";
            let ok_ty = self.world.tys.arg(ret_ty, 0);
            let err_ty = self.world.tys.arg(ret_ty, 1);
            let file_ty = self.world.tys.adt(file_adt, &[]);
            let file_res_ty = self.world.tys.adt(res_def, &[file_ty, err_ty]);
            let read_mname = if is_str { "read_to_string" } else { "read_to_end" };
            let read_fn = self
                .world
                .trait_method(read_trait, read_mname)
                .and_then(|m| self.world.resolve_trait_call(m, &[file_ty]));
            if let Some((impl_read, rargs)) = read_fn {
                let rargs_tup = self.world.tys.tuple(&rargs);
                if self.world.ext_mono(impl_read, rargs_tup).is_some()
                    && let Some(open_res) = self.emit_open_file_via_options(oo_adt, p_adt, pp, pl, false, file_res_ty, expr)?
                {
                    let read_abi = self.abi_for(impl_read, rargs_tup, expr)?;
                    let dest = self.dest(ret_ty)?;
                    let op_place = self.spill(open_res, file_res_ty)?;
                    let is_open_ok = self.variant_test(op_place, file_res_ty, ok_v)?;
                    let open_ok_bb = self.b.create_block();
                    let open_err_bb = self.b.create_block();
                    let join = self.b.create_block();
                    if let Some(c) = is_open_ok {
                        self.b.brif(c, open_ok_bb, &[], open_err_bb, &[]);
                    } else {
                        self.b.jump(open_ok_bb, &[]);
                    }

                    self.b.switch_to_block(open_err_bb);
                    let ep = self.project_field_any(op_place, file_res_ty, err_v, 0, expr)?;
                    let ev = self.read(ep, err_ty)?;
                    let er = self.construct(ret_ty, err_v, &[ev])?;
                    if let Some(d) = dest {
                        self.store(d, er, ret_ty)?;
                    }
                    self.b.jump(join, &[]);

                    self.b.switch_to_block(open_ok_bb);
                    let fp = self.project_field_any(op_place, file_res_ty, ok_v, 0, expr)?;
                    let file_addr = self.place_addr(fp, file_ty, expr)?;
                    let file_mut = self.world.tys.reference(file_ty, true);
                    let Some(buf_val) = self.lower_default_of_ty(ok_ty, expr)? else {
                        return Ok(None);
                    };
                    let buf_place = self.spill(buf_val, ok_ty)?;
                    let buf_addr = self.place_addr(buf_place, ok_ty, expr)?;
                    let buf_mut = self.world.tys.reference(ok_ty, true);
                    let read_res_ty = self.world.tys.adt(res_def, &[Tys::USIZE, err_ty]);
                    let rres = self.call_args(
                        &read_abi,
                        &[(V::Scalar(file_addr), file_mut), (V::Scalar(buf_addr), buf_mut)],
                        read_res_ty,
                    )?;
                    if !self.dead() && self.needs_drop(file_ty)? {
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(file_addr, file_ty, pad)?;
                    }
                    if !self.dead() {
                        let rp = self.spill(rres, read_res_ty)?;
                        let is_r_ok = self.variant_test(rp, read_res_ty, ok_v)?;
                        let r_ok_bb = self.b.create_block();
                        let r_err_bb = self.b.create_block();
                        if let Some(c) = is_r_ok {
                            self.b.brif(c, r_ok_bb, &[], r_err_bb, &[]);
                        } else {
                            self.b.jump(r_ok_bb, &[]);
                        }

                        self.b.switch_to_block(r_ok_bb);
                        let bv = self.read(buf_place, ok_ty)?;
                        let ov = self.construct(ret_ty, ok_v, &[bv])?;
                        if let Some(d) = dest {
                            self.store(d, ov, ret_ty)?;
                        }
                        self.b.jump(join, &[]);

                        self.b.switch_to_block(r_err_bb);
                        if self.needs_drop(ok_ty)? {
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(buf_addr, ok_ty, pad)?;
                        }
                        if !self.dead() {
                            let rep = self.project_field_any(rp, read_res_ty, err_v, 0, expr)?;
                            let rev = self.read(rep, err_ty)?;
                            let rer = self.construct(ret_ty, err_v, &[rev])?;
                            if let Some(d) = dest {
                                self.store(d, rer, ret_ty)?;
                            }
                            self.b.jump(join, &[]);
                        }
                    }

                    self.b.switch_to_block(join);
                    self.drop_temp_arg(drop_p)?;
                    return match dest {
                        Some(d) => self.read(d, ret_ty).map(Some),
                        None => Ok(Some(V::Zst)),
                    };
                }
            }
        }

        if path == "std::fs::write"
            && values.len() == 2
            && let Some(p_adt) = path_adt
            && let Some(oo_adt) = self.world.path_def("std::fs::OpenOptions")
            && let Some(file_adt) = self.world.path_def("std::fs::File")
            && let Some(write_trait) = self.world.path_def("std::io::Write")
            && let Some(res_def) = self.world.prelude_def("Result", true)
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.tys.a(ret_ty) == res_def
            && self.world.tys.args_of(ret_ty).len() == 2
            && let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok")
            && let Some(err_v) = self.adt_variant_by_name(res_def, "Err")
            && let Some((pp, pl, drop_p)) = self.extract_as_bytes_arg(values[0], expr)?
            && let Some((cp, cl, drop_c)) = self.extract_as_bytes_arg(values[1], expr)?
        {
            let err_ty = self.world.tys.arg(ret_ty, 1);
            let file_ty = self.world.tys.adt(file_adt, &[]);
            let file_res_ty = self.world.tys.adt(res_def, &[file_ty, err_ty]);
            let write_fn = self
                .world
                .trait_method(write_trait, "write")
                .and_then(|m| self.world.resolve_trait_call(m, &[file_ty]));
            if let Some((impl_write, wargs)) = write_fn {
                let wargs_tup = self.world.tys.tuple(&wargs);
                if self.world.ext_mono(impl_write, wargs_tup).is_some()
                    && let Some(open_res) = self.emit_open_file_via_options(oo_adt, p_adt, pp, pl, true, file_res_ty, expr)?
                {
                    let write_abi = self.abi_for(impl_write, wargs_tup, expr)?;
                    let dest = self.dest(ret_ty)?;
                    let op_place = self.spill(open_res, file_res_ty)?;
                    let is_open_ok = self.variant_test(op_place, file_res_ty, ok_v)?;
                    let open_ok_bb = self.b.create_block();
                    let open_err_bb = self.b.create_block();
                    let join = self.b.create_block();
                    if let Some(c) = is_open_ok {
                        self.b.brif(c, open_ok_bb, &[], open_err_bb, &[]);
                    } else {
                        self.b.jump(open_ok_bb, &[]);
                    }

                    self.b.switch_to_block(open_err_bb);
                    let ep = self.project_field_any(op_place, file_res_ty, err_v, 0, expr)?;
                    let ev = self.read(ep, err_ty)?;
                    let er = self.construct(ret_ty, err_v, &[ev])?;
                    if let Some(d) = dest {
                        self.store(d, er, ret_ty)?;
                    }
                    self.b.jump(join, &[]);

                    self.b.switch_to_block(open_ok_bb);
                    let fp = self.project_field_any(op_place, file_res_ty, ok_v, 0, expr)?;
                    let file_addr = self.place_addr(fp, file_ty, expr)?;
                    let file_mut = self.world.tys.reference(file_ty, true);
                    let bytes_sl = self.world.tys.slice(Tys::U8);
                    let bytes_ref = self.world.tys.reference(bytes_sl, false);
                    let wres_ty = self.world.tys.adt(res_def, &[Tys::USIZE, err_ty]);
                    let zero64 = self.b.iconst(Type::I64, 0);
                    let ptr_var = self.b.declare_var(Type::Ptr);
                    let rem_var = self.b.declare_var(Type::I64);
                    self.b.def_var(ptr_var, cp);
                    self.b.def_var(rem_var, cl);
                    let whdr = self.b.create_block();
                    let wbody = self.b.create_block();
                    let wok_bb = self.b.create_block();
                    let werr_bb = self.b.create_block();
                    let wdone_ok = self.b.create_block();
                    let wclose = self.b.create_block();
                    self.b.jump(whdr, &[]);

                    self.b.switch_to_block(whdr);
                    let rem = self.b.use_var(rem_var);
                    let more = self.b.icmp(IntCC::Ne, rem, zero64);
                    self.b.brif(more, wbody, &[], wdone_ok, &[]);

                    self.b.switch_to_block(wbody);
                    let cur_p = self.b.use_var(ptr_var);
                    let wr = self.call_args(
                        &write_abi,
                        &[(V::Scalar(file_addr), file_mut), (V::Pair(cur_p, rem), bytes_ref)],
                        wres_ty,
                    )?;
                    if !self.dead() {
                        let wp = self.spill(wr, wres_ty)?;
                        let is_w_ok = self.variant_test(wp, wres_ty, ok_v)?;
                        if let Some(c) = is_w_ok {
                            self.b.brif(c, wok_bb, &[], werr_bb, &[]);
                        } else {
                            self.b.jump(wok_bb, &[]);
                        }

                        self.b.switch_to_block(wok_bb);
                        let np = self.project_field_any(wp, wres_ty, ok_v, 0, expr)?;
                        let nv = self.read(np, Tys::USIZE)?;
                        let n = self.scalar(nv, Tys::USIZE)?;
                        let is_zero = self.b.icmp(IntCC::Eq, n, zero64);
                        let adv_bb = self.b.create_block();
                        self.b.brif(is_zero, wdone_ok, &[], adv_bb, &[]);

                        self.b.switch_to_block(adv_bb);
                        let n_p = self.b.cast(CastOp::Bitcast, Type::Ptr, n);
                        let next_p = self.b.binary(BinaryOp::Iadd, cur_p, n_p);
                        let next_rem = self.b.binary(BinaryOp::Isub, rem, n);
                        self.b.def_var(ptr_var, next_p);
                        self.b.def_var(rem_var, next_rem);
                        self.b.jump(whdr, &[]);

                        self.b.switch_to_block(werr_bb);
                        let wep = self.project_field_any(wp, wres_ty, err_v, 0, expr)?;
                        let wev = self.read(wep, err_ty)?;
                        let wer = self.construct(ret_ty, err_v, &[wev])?;
                        if let Some(d) = dest {
                            self.store(d, wer, ret_ty)?;
                        }
                        self.b.jump(wclose, &[]);
                    }

                    self.b.switch_to_block(wdone_ok);
                    let ov = self.construct(ret_ty, ok_v, &[V::Zst])?;
                    if let Some(d) = dest {
                        self.store(d, ov, ret_ty)?;
                    }
                    self.b.jump(wclose, &[]);

                    self.b.switch_to_block(wclose);
                    if self.needs_drop(file_ty)? {
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(file_addr, file_ty, pad)?;
                    }
                    if !self.dead() {
                        self.b.jump(join, &[]);
                    }

                    self.b.switch_to_block(join);
                    self.drop_temp_arg(drop_c)?;
                    self.drop_temp_arg(drop_p)?;
                    return match dest {
                        Some(d) => self.read(d, ret_ty).map(Some),
                        None => Ok(Some(V::Zst)),
                    };
                }
            }
        }

        if path == "std::env::var"
            && values.len() == 1
            && let Some(v) = self.try_lower_env_var(values[0], ret_ty, expr)?
        {
            return Ok(Some(v));
        }

        if path == "std::env::set_current_dir"
            && values.len() == 1
            && let Some(res_def) = self.world.prelude_def("Result", true)
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.tys.a(ret_ty) == res_def
            && self.world.tys.args_of(ret_ty).len() == 2
            && let (Some(ok_v), Some(err_v)) = (self.adt_variant_by_name(res_def, "Ok"), self.adt_variant_by_name(res_def, "Err"))
            && let Some((pp, pl, dp)) = self.extract_as_bytes_arg(values[0], expr)?
            && let Some((alloc_fn, dealloc_fn)) = self.alloc_import("__rust_alloc").zip(self.alloc_import("__rust_dealloc"))
        {
            let chdir_fn = self.ctx.get_or_declare_func(
                self.module,
                "chdir",
                Signature::new(&[Type::Ptr], &[Type::I32]),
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
            let zero8 = self.b.iconst(Type::I8, 0);
            let zero32 = self.b.iconst(Type::I32, 0);
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let sz = self.b.binary(BinaryOp::Iadd, pl, one64);
            let buf = self.b.call(alloc_fn, &[sz, one64], &[Type::Ptr])[0];
            let has_p = self.b.icmp(IntCC::Ne, pl, zero64);
            let cp = self.b.create_block();
            let after_cp = self.b.create_block();
            self.b.brif(has_p, cp, &[], after_cp, &[]);
            self.b.switch_to_block(cp);
            self.b.memcpy(buf, pp, pl);
            self.b.jump(after_cp, &[]);
            self.b.switch_to_block(after_cp);
            let plp = self.b.cast(CastOp::Bitcast, Type::Ptr, pl);
            let nul = self.b.binary(BinaryOp::Iadd, buf, plp);
            self.b.store(MemFlags::aligned(1), zero8, nul, 0);
            let rc = self.b.call(chdir_fn, &[buf], &[Type::I32])[0];
            self.b.call(dealloc_fn, &[buf, sz, one64], &[]);
            self.drop_temp_arg(dp)?;
            let dest = self.dest(ret_ty)?;
            let ok_bb = self.b.create_block();
            let err_bb = self.b.create_block();
            let join = self.b.create_block();
            let is_ok = self.b.icmp(IntCC::Eq, rc, zero32);
            self.b.brif(is_ok, ok_bb, &[], err_bb, &[]);
            self.b.switch_to_block(ok_bb);
            let ov = self.construct(ret_ty, ok_v, &[V::Zst])?;
            if let Some(d) = dest {
                self.store(d, ov, ret_ty)?;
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
            let err_val = V::Scalar(self.b.cast(CastOp::Bitcast, Type::Ptr, tagged));
            let ev = self.construct(ret_ty, err_v, &[err_val])?;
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

        if path == "std::env::set_var"
            && values.len() == 2
            && ret_ty == Tys::UNIT
            && let Some((kp, kl, dk)) = self.extract_as_bytes_arg(values[0], expr)?
            && let Some((vp, vl, dv)) = self.extract_as_bytes_arg(values[1], expr)?
            && let Some((alloc_fn, dealloc_fn)) = self.alloc_import("__rust_alloc").zip(self.alloc_import("__rust_dealloc"))
        {
            let setenv_fn = self.ctx.get_or_declare_func(
                self.module,
                "setenv",
                Signature::new(&[Type::Ptr, Type::Ptr, Type::I32], &[Type::I32]),
                Linkage::Import,
                Visibility::Default,
            );
            let zero8 = self.b.iconst(Type::I8, 0);
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let one32 = self.b.iconst(Type::I32, 1);
            let ksz = self.b.binary(BinaryOp::Iadd, kl, one64);
            let kbuf = self.b.call(alloc_fn, &[ksz, one64], &[Type::Ptr])[0];
            let has_k = self.b.icmp(IntCC::Ne, kl, zero64);
            let cpk = self.b.create_block();
            let ak = self.b.create_block();
            self.b.brif(has_k, cpk, &[], ak, &[]);
            self.b.switch_to_block(cpk);
            self.b.memcpy(kbuf, kp, kl);
            self.b.jump(ak, &[]);
            self.b.switch_to_block(ak);
            let klp = self.b.cast(CastOp::Bitcast, Type::Ptr, kl);
            let kn = self.b.binary(BinaryOp::Iadd, kbuf, klp);
            self.b.store(MemFlags::aligned(1), zero8, kn, 0);
            let vsz = self.b.binary(BinaryOp::Iadd, vl, one64);
            let vbuf = self.b.call(alloc_fn, &[vsz, one64], &[Type::Ptr])[0];
            let has_v = self.b.icmp(IntCC::Ne, vl, zero64);
            let cpv = self.b.create_block();
            let av = self.b.create_block();
            self.b.brif(has_v, cpv, &[], av, &[]);
            self.b.switch_to_block(cpv);
            self.b.memcpy(vbuf, vp, vl);
            self.b.jump(av, &[]);
            self.b.switch_to_block(av);
            let vlp = self.b.cast(CastOp::Bitcast, Type::Ptr, vl);
            let vn = self.b.binary(BinaryOp::Iadd, vbuf, vlp);
            self.b.store(MemFlags::aligned(1), zero8, vn, 0);
            let _ = self.b.call(setenv_fn, &[kbuf, vbuf, one32], &[Type::I32]);
            self.b.call(dealloc_fn, &[vbuf, vsz, one64], &[]);
            self.b.call(dealloc_fn, &[kbuf, ksz, one64], &[]);
            self.drop_temp_arg(dv)?;
            self.drop_temp_arg(dk)?;
            return Ok(Some(V::Zst));
        }

        if path == "std::env::remove_var"
            && values.len() == 1
            && ret_ty == Tys::UNIT
            && let Some((kp, kl, dk)) = self.extract_as_bytes_arg(values[0], expr)?
            && let Some((alloc_fn, dealloc_fn)) = self.alloc_import("__rust_alloc").zip(self.alloc_import("__rust_dealloc"))
        {
            let unsetenv_fn = self.ctx.get_or_declare_func(
                self.module,
                "unsetenv",
                Signature::new(&[Type::Ptr], &[Type::I32]),
                Linkage::Import,
                Visibility::Default,
            );
            let zero8 = self.b.iconst(Type::I8, 0);
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let ksz = self.b.binary(BinaryOp::Iadd, kl, one64);
            let kbuf = self.b.call(alloc_fn, &[ksz, one64], &[Type::Ptr])[0];
            let has_k = self.b.icmp(IntCC::Ne, kl, zero64);
            let cpk = self.b.create_block();
            let ak = self.b.create_block();
            self.b.brif(has_k, cpk, &[], ak, &[]);
            self.b.switch_to_block(cpk);
            self.b.memcpy(kbuf, kp, kl);
            self.b.jump(ak, &[]);
            self.b.switch_to_block(ak);
            let klp = self.b.cast(CastOp::Bitcast, Type::Ptr, kl);
            let kn = self.b.binary(BinaryOp::Iadd, kbuf, klp);
            self.b.store(MemFlags::aligned(1), zero8, kn, 0);
            let _ = self.b.call(unsetenv_fn, &[kbuf], &[Type::I32]);
            self.b.call(dealloc_fn, &[kbuf, ksz, one64], &[]);
            self.drop_temp_arg(dk)?;
            return Ok(Some(V::Zst));
        }

        if path == "std::fs::remove_dir"
            && values.len() == 1
            && let Some((p, l, drop_p)) = self.extract_as_bytes_arg(values[0], expr)?
            && let Some(v) = self.emit_posix_fs_op1("rmdir", p, l, ret_ty, expr)?
        {
            self.drop_temp_arg(drop_p)?;
            return Ok(Some(v));
        }

        if path == "std::fs::create_dir"
            && values.len() == 1
            && let Some((p, l, drop_p)) = self.extract_as_bytes_arg(values[0], expr)?
            && let Some(res_def) = self.world.prelude_def("Result", true)
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.tys.a(ret_ty) == res_def
            && self.world.tys.args_of(ret_ty).len() == 2
            && let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok")
            && let Some(err_v) = self.adt_variant_by_name(res_def, "Err")
            && let Some((alloc_fn, dealloc_fn)) = self.alloc_import("__rust_alloc").zip(self.alloc_import("__rust_dealloc"))
        {
            let err_ty = self.world.tys.arg(ret_ty, 1);
            let mkdir_fn = self.ctx.get_or_declare_func(
                self.module,
                "mkdir",
                Signature::new(&[Type::Ptr, Type::I32], &[Type::I32]),
                Linkage::Import,
                Visibility::Default,
            );
            let zero8 = self.b.iconst(Type::I8, 0);
            let zero32 = self.b.iconst(Type::I32, 0);
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let mode_v = self.b.iconst(Type::I32, 0o777);
            let bsz = self.b.binary(BinaryOp::Iadd, l, one64);
            let buf = self.b.call(alloc_fn, &[bsz, one64], &[Type::Ptr])[0];
            let has_b = self.b.icmp(IntCC::Ne, l, zero64);
            let cp = self.b.create_block();
            let run = self.b.create_block();
            self.b.brif(has_b, cp, &[], run, &[]);
            self.b.switch_to_block(cp);
            self.b.memcpy(buf, p, l);
            self.b.jump(run, &[]);
            self.b.switch_to_block(run);
            let lp = self.b.cast(CastOp::Bitcast, Type::Ptr, l);
            let nul = self.b.binary(BinaryOp::Iadd, buf, lp);
            self.b.store(MemFlags::aligned(1), zero8, nul, 0);
            let rc = self.b.call(mkdir_fn, &[buf, mode_v], &[Type::I32])[0];
            self.b.call(dealloc_fn, &[buf, bsz, one64], &[]);
            let dest = self.dest(ret_ty)?;
            let ok = self.b.icmp(IntCC::Eq, rc, zero32);
            let ok_bb = self.b.create_block();
            let err_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(ok, ok_bb, &[], err_bb, &[]);
            self.b.switch_to_block(ok_bb);
            let ov = self.construct(ret_ty, ok_v, &[V::Zst])?;
            if let Some(d) = dest {
                self.store(d, ov, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(err_bb);
            if let Some(err_val) = self.emit_last_os_error(err_ty, expr)? {
                let ev = self.construct(ret_ty, err_v, &[err_val])?;
                if let Some(d) = dest {
                    self.store(d, ev, ret_ty)?;
                }
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(join);
            self.drop_temp_arg(drop_p)?;
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }

        if path == "std::fs::rename"
            && values.len() == 2
            && let Some((ap, al, drop_a)) = self.extract_as_bytes_arg(values[0], expr)?
            && let Some((bp, bl, drop_b)) = self.extract_as_bytes_arg(values[1], expr)?
            && let Some(v) = self.emit_posix_fs_op2("rename", ap, al, bp, bl, ret_ty, expr)?
        {
            self.drop_temp_arg(drop_b)?;
            self.drop_temp_arg(drop_a)?;
            return Ok(Some(v));
        }

        let sys_path = match (path.as_str(), values.len()) {
            ("std::fs::hard_link", 2) => Some("std::sys::fs::hard_link"),
            ("std::fs::remove_file", 1) => Some("std::sys::fs::remove_file"),
            _ => None,
        };
        if let Some(sys_path) = sys_path
            && let Some(p_adt) = path_adt
            && let Some(op) = self.world.ext_def_by_path(sys_path)
            && self.world.ext_mono(op, Tys::UNIT).is_some()
        {
            let path_ty = self.world.tys.adt(p_adt, &[]);
            let path_ref = self.world.tys.reference(path_ty, false);
            let sig = self.world.ext_def_ty(op);
            if sig.is_none() || self.world.tys.kind(sig) != K::FnPtr {
                return Ok(None);
            }
            let signature = self.world.tys.args_of(sig);
            if signature.len() != values.len() + 1
                || signature[values.len()] != ret_ty
                || !signature[..values.len()].iter().all(|&t| t == path_ref)
            {
                return Ok(None);
            }
            let mut args = [(V::Zst, path_ref); 2];
            let mut drops = [None; 2];
            for (i, &value) in values.iter().enumerate() {
                let Some((arg, drop)) = self.fs_path_arg(value, path_ty, expr)? else {
                    return Ok(None);
                };
                args[i].0 = arg;
                drops[i] = drop;
            }
            let abi = self.abi_for(op, Tys::UNIT, expr)?;
            let result = self.call_args(&abi, &args[..values.len()], ret_ty)?;
            for drop in drops.into_iter().rev() {
                self.drop_temp_arg(drop)?;
            }
            return Ok(Some(result));
        }

        if path == "std::fs::remove_file"
            && values.len() == 1
            && let Some((p, l, drop_p)) = self.extract_as_bytes_arg(values[0], expr)?
            && let Some(v) = self.emit_posix_fs_op1("unlink", p, l, ret_ty, expr)?
        {
            self.drop_temp_arg(drop_p)?;
            return Ok(Some(v));
        }

        if path == "std::fs::metadata"
            && values.len() == 1
            && let Some(p_adt) = path_adt
            && let Some(oo_adt) = self.world.path_def("std::fs::OpenOptions")
            && let Some(file_adt) = self.world.path_def("std::fs::File")
            && let Some(res_def) = self.world.prelude_def("Result", true)
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.tys.a(ret_ty) == res_def
            && self.world.tys.args_of(ret_ty).len() == 2
            && let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok")
            && let Some(err_v) = self.adt_variant_by_name(res_def, "Err")
            && let Some((pp, pl, drop_p)) = self.extract_as_bytes_arg(values[0], expr)?
        {
            let err_ty = self.world.tys.arg(ret_ty, 1);
            let file_ty = self.world.tys.adt(file_adt, &[]);
            let file_ref = self.world.tys.reference(file_ty, false);
            let file_res_ty = self.world.tys.adt(res_def, &[file_ty, err_ty]);
            if let Some((mdef, _)) = self.world.ext_methods(file_ty, "metadata", true).first().copied()
                && self.world.ext_mono(mdef, Tys::UNIT).is_some()
                && let Some(open_res) = self.emit_open_file_via_options(oo_adt, p_adt, pp, pl, false, file_res_ty, expr)?
            {
                let dest = self.dest(ret_ty)?;
                let op_place = self.spill(open_res, file_res_ty)?;
                let is_open_ok = self.variant_test(op_place, file_res_ty, ok_v)?;
                let ok_bb = self.b.create_block();
                let err_bb = self.b.create_block();
                let join = self.b.create_block();
                if let Some(c) = is_open_ok {
                    self.b.brif(c, ok_bb, &[], err_bb, &[]);
                } else {
                    self.b.jump(ok_bb, &[]);
                }
                self.b.switch_to_block(err_bb);
                let ep = self.project_field_any(op_place, file_res_ty, err_v, 0, expr)?;
                let ev = self.read(ep, err_ty)?;
                let er = self.construct(ret_ty, err_v, &[ev])?;
                if let Some(d) = dest {
                    self.store(d, er, ret_ty)?;
                }
                self.b.jump(join, &[]);

                self.b.switch_to_block(ok_bb);
                let fp = self.project_field_any(op_place, file_res_ty, ok_v, 0, expr)?;
                let file_addr = self.place_addr(fp, file_ty, expr)?;
                if let Some(mres) = self.call_std_non_generic_fn(mdef, &[(V::Scalar(file_addr), file_ref)], ret_ty, expr)? {
                    if let Some(d) = dest {
                        self.store(d, mres, ret_ty)?;
                    }
                    if self.needs_drop(file_ty)? {
                        let pad = self.cleanup_pad()?;
                        self.drop_glue(file_addr, file_ty, pad)?;
                    }
                    if !self.dead() {
                        self.b.jump(join, &[]);
                    }
                }
                self.b.switch_to_block(join);
                self.drop_temp_arg(drop_p)?;
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }

        if path == "std::fs::read_dir"
            && values.len() == 1
            && let Some(p_adt) = path_adt
            && let Some((p, l, drop_p)) = self.extract_as_bytes_arg(values[0], expr)?
        {
            let path_ty = self.world.tys.adt(p_adt, &[]);
            let path_ref = self.world.tys.reference(path_ty, false);
            if let Some(fdef) = self.world.ext_def_by_path("std::sys::fs::read_dir")
                && let Some(res) = self.call_std_non_generic_fn(fdef, &[(V::Pair(p, l), path_ref)], ret_ty, expr)?
            {
                self.drop_temp_arg(drop_p)?;
                return Ok(Some(res));
            }
            if let Some((mdef, _)) = self.world.ext_methods(path_ty, "read_dir", true).first().copied()
                && let Some(res) = self.call_std_non_generic_fn(mdef, &[(V::Pair(p, l), path_ref)], ret_ty, expr)?
            {
                self.drop_temp_arg(drop_p)?;
                return Ok(Some(res));
            }
        }

        if path == "std::fs::create_dir_all"
            && values.len() == 1
            && let Some(p_adt) = path_adt
            && let Some(db_adt) = self.world.path_def("std::fs::DirBuilder")
            && let Some((p, l, drop_p)) = self.extract_as_bytes_arg(values[0], expr)?
        {
            let path_ty = self.world.tys.adt(p_adt, &[]);
            let path_ref = self.world.tys.reference(path_ty, false);
            let db_ty = self.world.tys.adt(db_adt, &[]);
            let db_ref = self.world.tys.reference(db_ty, false);
            if let Some((cr_def, _)) = self.world.ext_methods(db_ty, "_create", true).first().copied()
                && let Some((in_off, in_ty)) = self.field_offset_by_name(db_ty, "inner")?
                && let Some((rec_off, _)) = self.field_offset_by_name(db_ty, "recursive")?
                && let Some((mode_rel, _)) = self.field_offset_by_name(in_ty, "mode")?
            {
                let db_lay = self.lay(db_ty)?;
                let db_a = self.slot(db_lay.size.max(1), db_lay.align.max(1))?;
                let mode_v = self.b.iconst(Type::I32, 0o777);
                let one8 = self.b.iconst(Type::I8, 1);
                self.b.store(MemFlags::aligned(4), mode_v, db_a, (in_off + mode_rel) as i32);
                self.b.store(MemFlags::aligned(1), one8, db_a, rec_off as i32);
                if let Some(res) =
                    self.call_std_non_generic_fn(cr_def, &[(V::Scalar(db_a), db_ref), (V::Pair(p, l), path_ref)], ret_ty, expr)?
                {
                    self.drop_temp_arg(drop_p)?;
                    return Ok(Some(res));
                }
            }
        }

        if ((name == "channel" && values.is_empty() && path == "std::sync::mpsc::channel")
            || (name == "sync_channel" && values.len() == 1 && path == "std::sync::mpsc::sync_channel"))
            && self.world.tys.kind(ret_ty) == K::Tuple
            && self.world.tys.args_of(ret_ty).len() == 2
            && let Some(res) = self.try_lower_mpsc_channel(ret_ty, values.first().copied())?
        {
            return Ok(Some(res));
        }
        if name == "new"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "std::process::Command"
            && let Some((in_off, sys_cmd_ty)) = self.field_offset_by_name(ret_ty, "inner")?
            && let Some(os_adt) = self.world.path_def("std::ffi::os_str::OsStr")
            && let Some((p, l, drop_p)) = self.extract_as_bytes_arg(values[0], expr)?
            && let Some((new_def, _)) = self.world.ext_methods(sys_cmd_ty, "new", false).first().copied()
        {
            let os_adt_ty = self.world.tys.adt(os_adt, &[]);
            let os_ref = self.world.tys.reference(os_adt_ty, false);
            if let Some(inner_v) = self.call_std_non_generic_fn(new_def, &[(V::Pair(p, l), os_ref)], sys_cmd_ty, expr)? {
                self.drop_temp_arg(drop_p)?;
                let lay = self.lay(ret_ty)?;
                let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
                let dst = self.ptr_add(slot, in_off);
                self.store(Place::Mem(dst, None), inner_v, sys_cmd_ty)?;
                return self.canonical_owned(slot, ret_ty).map(Some);
            }
        }
        if matches!(name, "copy" | "symlink" | "hard_link")
            && values.len() == 2
            && let Some(p_adt) = path_adt
            && let Some((p0, l0, d0)) = self.extract_as_bytes_arg(values[0], expr)?
            && let Some((p1, l1, d1)) = self.extract_as_bytes_arg(values[1], expr)?
        {
            let sys_name = match name {
                "copy" => "std::sys::fs::copy",
                "hard_link" => "std::sys::fs::link",
                _ => "std::sys::fs::symlink",
            };
            if let Some(fdef) = self.world.ext_def_by_path(sys_name) {
                let p_adt_ty = self.world.tys.adt(p_adt, &[]);
                let path_ref = self.world.tys.reference(p_adt_ty, false);
                if let Some(res) =
                    self.call_std_non_generic_fn(fdef, &[(V::Pair(p0, l0), path_ref), (V::Pair(p1, l1), path_ref)], ret_ty, expr)?
                {
                    self.drop_temp_arg(d1)?;
                    self.drop_temp_arg(d0)?;
                    return Ok(Some(res));
                }
            }
            if matches!(name, "symlink" | "hard_link") {
                let posix_fn = if name == "hard_link" { "link" } else { "symlink" };
                if let Some(res) = self.emit_posix_fs_op2(posix_fn, p0, l0, p1, l1, ret_ty, expr)? {
                    self.drop_temp_arg(d1)?;
                    self.drop_temp_arg(d0)?;
                    return Ok(Some(res));
                }
            }
            if name == "copy"
                && let Some(res) = self.emit_posix_fs_copy(p0, l0, p1, l1, ret_ty, expr)?
            {
                self.drop_temp_arg(d1)?;
                self.drop_temp_arg(d0)?;
                return Ok(Some(res));
            }
        }
        if matches!(name, "read_link" | "canonicalize" | "symlink_metadata")
            && values.len() == 1
            && let Some(p_adt) = path_adt
            && let Some((p, l, drop_p)) = self.extract_as_bytes_arg(values[0], expr)?
        {
            let p_adt_ty = self.world.tys.adt(p_adt, &[]);
            let path_ref = self.world.tys.reference(p_adt_ty, false);
            let sys_name = match name {
                "read_link" => "std::sys::fs::read_link",
                "canonicalize" => "std::sys::fs::canonicalize",
                _ => "std::sys::fs::lstat",
            };
            if let Some(fdef) = self.world.ext_def_by_path(sys_name)
                && let Some(res) = self.call_std_non_generic_fn(fdef, &[(V::Pair(p, l), path_ref)], ret_ty, expr)?
            {
                self.drop_temp_arg(drop_p)?;
                return Ok(Some(res));
            }
            if let Some((mdef, _)) = self.world.ext_methods(p_adt_ty, name, true).first().copied()
                && let Some(res) = self.call_std_non_generic_fn(mdef, &[(V::Pair(p, l), path_ref)], ret_ty, expr)?
            {
                self.drop_temp_arg(drop_p)?;
                return Ok(Some(res));
            }
            if name == "symlink_metadata"
                && let Some(res) = self.emit_posix_fs_lstat(p, l, ret_ty, expr)?
            {
                self.drop_temp_arg(drop_p)?;
                return Ok(Some(res));
            }
        }
        if path == "std::path::absolute"
            && values.len() == 1
            && let Some((p, l, drop_p)) = self.extract_as_bytes_arg(values[0], expr)?
            && let Some(res) = self.emit_posix_path_absolute(p, l, ret_ty, expr)?
        {
            self.drop_temp_arg(drop_p)?;
            return Ok(Some(res));
        }
        if path == "std::env::split_paths"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(ret_ty)) == "std::env::SplitPaths"
            && let Some((p, l, None)) = self.extract_as_bytes_arg(values[0], expr)?
        {
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(24), lay.align.max(8))?;
            let zero64 = self.b.iconst(Type::I64, 0);
            self.b.store(MemFlags::aligned(8), p, slot, 0);
            self.b.store(MemFlags::aligned(8), l, slot, 8);
            self.b.store(MemFlags::aligned(8), zero64, slot, 16);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        if path == "std::env::join_paths"
            && values.len() == 1
            && let Some(res) = self.emit_posix_env_join_paths(values[0], ret_ty, expr)?
        {
            return Ok(Some(res));
        }
        if name == "remove_dir_all"
            && values.len() == 1
            && let Some(p_adt) = path_adt
            && let Some((p, l, drop_p)) = self.extract_as_bytes_arg(values[0], expr)?
        {
            if let Some(fdef) = self.world.ext_def_by_path("std::sys::fs::remove_dir_all") {
                let p_adt_ty = self.world.tys.adt(p_adt, &[]);
                let path_ref = self.world.tys.reference(p_adt_ty, false);
                if let Some(res) = self.call_std_non_generic_fn(fdef, &[(V::Pair(p, l), path_ref)], ret_ty, expr)? {
                    self.drop_temp_arg(drop_p)?;
                    return Ok(Some(res));
                }
            }
            if let Some(res) = self.emit_posix_fs_remove_dir_all(p, l, ret_ty, expr)? {
                self.drop_temp_arg(drop_p)?;
                return Ok(Some(res));
            }
        }
        if name == "set_permissions"
            && values.len() == 2
            && let Some(p_adt) = path_adt
            && let Some((p, l, drop_p)) = self.extract_as_bytes_arg(values[0], expr)?
            && self.world.tys.kind(values[1].1) == K::Adt
            && self.world.path_small(self.world.tys.a(values[1].1)) == "std::fs::Permissions"
        {
            let perm_ty = values[1].1;
            let perm_adt = self.world.tys.a(perm_ty);
            if let Some(fdef) = self.world.ext_def_by_path("std::sys::fs::set_permissions")
                && self.world.load_adt(perm_adt)
                && !self.world.def_fields[perm_adt as usize].is_empty()
            {
                let (fl, ftys) = self.field_layout(perm_ty, NONE)?;
                let inner_perm_ty = ftys[0];
                let pp = self.spill(values[1].0, perm_ty)?;
                let pa = self.place_addr(pp, perm_ty, expr)?;
                let inner_ptr = self.ptr_add(pa, fl.offsets[0]);
                let inner_perm_v = self.read(Place::Mem(inner_ptr, None), inner_perm_ty)?;
                let p_adt_ty = self.world.tys.adt(p_adt, &[]);
                let path_ref = self.world.tys.reference(p_adt_ty, false);
                if let Some(res) =
                    self.call_std_non_generic_fn(fdef, &[(V::Pair(p, l), path_ref), (inner_perm_v, inner_perm_ty)], ret_ty, expr)?
                {
                    self.drop_temp_arg(drop_p)?;
                    return Ok(Some(res));
                }
            }
            if let Some(res) = self.emit_posix_fs_chmod(p, l, values[1].0, perm_ty, ret_ty, expr)? {
                self.drop_temp_arg(drop_p)?;
                return Ok(Some(res));
            }
        }

        if matches!(name, "open" | "create")
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty).len() == 2
            && self.world.tys.kind(self.world.tys.arg(ret_ty, 0)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.arg(ret_ty, 0))) == "std::fs::File"
            && let Some(p_adt) = path_adt
            && let Some(oo_adt) = self.world.path_def("std::fs::OpenOptions")
            && let Some((p, l, drop_p)) = self.extract_as_bytes_arg(values[0], expr)?
            && let Some(res) = self.emit_open_file_via_options(oo_adt, p_adt, p, l, name == "create", ret_ty, expr)?
        {
            self.drop_temp_arg(drop_p)?;
            return Ok(Some(res));
        }
        if name == "connect"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty).len() == 2
            && self.world.tys.kind(self.world.tys.arg(ret_ty, 0)) == K::Adt
            && self.world.path_small(self.world.tys.a(self.world.tys.arg(ret_ty, 0))) == "std::os::unix::net::stream::UnixStream"
            && let Some(&(ca_def, _)) = self.world.ext_methods(self.world.tys.arg(ret_ty, 0), "connect_addr", false).first()
            && let Some((p, l, drop_p)) = self.extract_as_bytes_arg(values[0], expr)?
        {
            let ca_sig = self.world.ext_def_ty(ca_def);
            let sa_ty_opt = if !ca_sig.is_none()
                && self.world.tys.kind(ca_sig) == K::FnPtr
                && self.world.tys.args_of(ca_sig).len() >= 2
                && self.world.tys.kind(self.world.tys.arg(ca_sig, 0)).is_ref()
            {
                Some(self.world.tys.inner(self.world.tys.arg(ca_sig, 0)))
            } else {
                self.world
                    .path_def("std::os::unix::net::addr::SocketAddr")
                    .or_else(|| self.world.path_def("std::os::unix::net::SocketAddr"))
                    .map(|adt| self.world.tys.adt(adt, &[]))
            };
            if let Some(sa_ty) = sa_ty_opt {
                let sa_lay = self.lay(sa_ty)?;
                let (addr_off, len_off, un_size) = if let Some((ao, un_ty)) = self.field_offset_by_name(sa_ty, "addr")?
                    && let Some((lo, _)) = self.field_offset_by_name(sa_ty, "len")?
                {
                    (ao, lo, self.lay(un_ty)?.size)
                } else if sa_lay.size == 116 {
                    (0u64, 112u64, 110u64)
                } else {
                    (0u64, 0u64, 0u64)
                };
                if un_size == 110 {
                    let max_bytes = 108u64;
                    let path_off = 2u64;
                    let slot = self.slot(sa_lay.size.max(1), sa_lay.align.max(1))?;
                    let zero8 = self.b.iconst(Type::I8, 0);
                    let total_sz = self.b.iconst(Type::I64, sa_lay.size as u128);
                    self.b.memset(slot, zero8, total_sz);
                    let fam_ptr = self.ptr_add(slot, addr_off);
                    let af_unix = self.b.iconst(Type::I16, 1);
                    self.b.store(MemFlags::aligned(2), af_unix, fam_ptr, 0);
                    let max_v = self.b.iconst(Type::I64, max_bytes as u128);
                    let fits = self.b.icmp(IntCC::Ule, l, max_v);
                    let copy_bb = self.b.create_block();
                    let bad_bb = self.b.create_block();
                    let call_bb = self.b.create_block();
                    let slen_var = self.b.declare_var(Type::I32);
                    self.b.brif(fits, copy_bb, &[], bad_bb, &[]);

                    self.b.switch_to_block(copy_bb);
                    let dst_path = self.ptr_add(slot, addr_off + path_off);
                    self.b.memcpy(dst_path, p, l);
                    let lt_max = self.b.icmp(IntCC::Ult, l, max_v);
                    let extra = self.b.cast(CastOp::Zext, Type::I64, lt_max);
                    let base_off = self.b.iconst(Type::I64, path_off as u128);
                    let l1 = self.b.binary(BinaryOp::Iadd, base_off, l);
                    let l2 = self.b.binary(BinaryOp::Iadd, l1, extra);
                    let l32 = self.b.cast(CastOp::Trunc, Type::I32, l2);
                    self.b.def_var(slen_var, l32);
                    self.b.jump(call_bb, &[]);

                    self.b.switch_to_block(bad_bb);
                    let zero32 = self.b.iconst(Type::I32, 0);
                    self.b.def_var(slen_var, zero32);
                    self.b.jump(call_bb, &[]);

                    self.b.switch_to_block(call_bb);
                    let len_ptr = self.ptr_add(slot, len_off);
                    let slen_v = self.b.use_var(slen_var);
                    self.b.store(MemFlags::aligned(4), slen_v, len_ptr, 0);
                    let sa_ref = self.world.tys.reference(sa_ty, false);
                    let ca_abi = self.abi_for(ca_def, Tys::UNIT, expr)?;
                    let res = self.call_args(&ca_abi, &[(V::Scalar(slot), sa_ref)], ret_ty)?;
                    self.drop_temp_arg(drop_p)?;
                    return Ok(Some(res));
                }
            }
        }
        Ok(None)
    }

    fn ensure_os_error_decoder(&mut self, kind_ty: Ty, kind_ir: Type) -> Option<FuncId> {
        use nanorust_export::mir::{Body, Op, Operand, Rvalue, Statement, Terminator};
        use nanorust_export::{S, schema};

        let name = "__front_decode_error_kind";
        if let Some(&id) = self.ctx.fn_by_name.get(name) {
            return Some(id);
        }
        let rec_id = self.world.ext.recs.iter().position(|rec| rec.krate() == "std")?;
        let rec = self.world.ext.recs[rec_id];
        let row = (0..rec.rows(S::MirDef)).find(|&row| {
            let def = rec.u32(S::MirDef, row);
            rec.def_name(def) == "decode_error_kind"
                && rec.def_path_string(def).starts_with("std::sys::io::error::")
                && rec.u32(S::MirFlags, row) == schema::MIR_NOT_PROMOTED
        })?;
        let body = Body::new(&rec, row);
        let mut locals = body.locals();
        let result = locals.next()?.0;
        if body.arg_count() != 1
            || body.block_count() == 0
            || self.world.rec_ty(rec_id as u16, result)? != kind_ty
            || self.world.rec_ty(rec_id as u16, locals.next()?.0)? != Tys::I32
        {
            return None;
        }
        let sig = Signature::new(&[Type::I32], &[kind_ir]);
        let mut fb = FunctionBuilder::new(&sig);
        let code = fb.block_params(fb.entry_block())[0];
        let kind = fb.declare_var(kind_ir);
        let mut blocks = vec![fb.entry_block()];
        blocks.extend((1..body.block_count()).map(|_| fb.create_block()));
        for (index, &block) in blocks.iter().enumerate() {
            fb.switch_to_block(block);
            for op in body.block(index as u32).ops() {
                match op {
                    Op::Terminator(Terminator::Switch {
                        discr: Operand::Copy(place),
                        targets,
                        otherwise,
                    }) if place.local == 1 && place.projection_count() == 0 => {
                        let mut cases = Vec::new();
                        for (value, target) in targets.iter() {
                            cases.push((value, *blocks.get(target as usize)?));
                        }
                        fb.switch(code, &cases, *blocks.get(otherwise as usize)?);
                    }
                    Op::Statement(Statement::Assign {
                        place,
                        rvalue:
                            Rvalue::Use {
                                operand: Operand::Const(c),
                                ..
                            },
                    }) if place.local == 0 && place.projection_count() == 0 => {
                        let c = c as usize;
                        if rec.u8(S::McKind, c) != schema::MC_INT || rec.u32(S::McTy, c) != result {
                            return None;
                        }
                        let value = fb.iconst(kind_ir, rec.u128(S::McValue, c));
                        fb.def_var(kind, value);
                    }
                    Op::Terminator(Terminator::Goto { target }) => fb.jump(*blocks.get(target as usize)?, &[]),
                    Op::Terminator(Terminator::Return) => {
                        let value = fb.use_var(kind);
                        fb.ret(&[value]);
                    }
                    _ => return None,
                }
            }
        }
        let id = self
            .ctx
            .get_or_declare_func(self.module, name, sig, Linkage::Local, Visibility::Default);
        self.module.funcs[id].body = Some(fb.finish());
        Some(id)
    }

    fn io_error_kind(&mut self, name: &str, expr: u32) -> R<(Ty, Value)> {
        let Some(def) = self
            .world
            .ext_def_by_path("core::io::error::ErrorKind")
            .or_else(|| self.world.ext_def_by_path("std::io::error::ErrorKind"))
        else {
            return crate::unsupported("sysroot ErrorKind", expr);
        };
        let Some(variant) = self.adt_variant_by_name(def, name) else {
            return crate::unsupported("sysroot ErrorKind variant", expr);
        };
        let ty = self.world.tys.adt(def, &[]);
        let kind = self.construct(ty, variant, &[])?;
        Ok((ty, self.scalar(kind, ty)?))
    }

    fn io_custom_layout(&mut self, expr: u32) -> R<(Ty, u64, Ty, u64, Ty)> {
        let def = self
            .world
            .ext_def_by_path("core::io::error::Custom")
            .or_else(|| self.world.ext_def_by_path("std::io::error::Custom"))
            .ok_or(Error::Unsupported("I/O custom error", expr))?;
        let ty = self.world.tys.adt(def, &[]);
        let (kind_off, kind_ty) = self
            .field_offset_by_name(ty, "kind")?
            .ok_or(Error::Unsupported("I/O custom kind", expr))?;
        let (error_off, boxed) = self
            .field_offset_by_name(ty, "error")?
            .ok_or(Error::Unsupported("I/O custom payload", expr))?;
        let layout = self.lay(ty)?;
        if layout.align < 4
            || self.world.tys.kind(boxed) != K::Adt
            || !(self.world.lang_def("owned_box") == Some(self.world.tys.a(boxed))
                || self.world.path_eq(self.world.tys.a(boxed), "core::ptr::non_null::NonNull"))
            || self.world.tys.args_of(boxed).is_empty()
            || self.world.tys.kind(self.world.tys.arg(boxed, 0)) != K::Dyn
            || self.lay(boxed)?.size != 16
        {
            let payload = self.world.ty_name(boxed);
            return Err(Error::Type(
                format!(
                    "unsupported I/O custom layout {payload}, alignment {}, kind {kind_off}, error {error_off}",
                    layout.align
                ),
                expr,
            ));
        }
        Ok((ty, kind_off, kind_ty, error_off, boxed))
    }

    fn io_error_drop_callbacks(&mut self, ty: Ty, error_off: u64, expr: u32) -> R<(FuncId, FuncId)> {
        let dealloc = self
            .alloc_import("__rust_dealloc")
            .ok_or(Error::Unsupported("I/O error deallocation", expr))?;
        let thin = Signature::new(&[Type::Ptr], &[]);
        let wide = Signature::new(&[Type::Ptr, Type::Ptr], &[]);
        let inner = self.ctx.get_or_declare_func(
            self.module,
            "__front_io_error_drop_inner",
            wide.clone(),
            Linkage::Local,
            Visibility::Default,
        );
        let outer = self.ctx.get_or_declare_func(
            self.module,
            "__front_io_error_drop_outer",
            thin.clone(),
            Linkage::Local,
            Visibility::Default,
        );
        if self.module.func(inner).body.is_none() {
            let mut fb = FunctionBuilder::new(&wide);
            let params = fb.block_params(fb.entry_block()).to_vec();
            let (data, vt) = (params[0], params[1]);
            let drop_fn = fb.load(Type::Ptr, MemFlags::aligned(8), vt, 0);
            let null = fb.iconst(Type::Ptr, 0);
            let needs_drop = fb.icmp(IntCC::Ne, drop_fn, null);
            let run = fb.create_block();
            let check = fb.create_block();
            let free = fb.create_block();
            let done = fb.create_block();
            fb.brif(needs_drop, run, &[], check, &[]);
            fb.switch_to_block(run);
            let sig = self.module.add_sig(thin.clone());
            fb.call_indirect(sig, drop_fn, &[data], &[]);
            fb.jump(check, &[]);
            fb.switch_to_block(check);
            let size = fb.load(Type::I64, MemFlags::aligned(8), vt, 8);
            let zero = fb.iconst(Type::I64, 0);
            let nonzero = fb.icmp(IntCC::Ne, size, zero);
            fb.brif(nonzero, free, &[], done, &[]);
            fb.switch_to_block(free);
            let align = fb.load(Type::I64, MemFlags::aligned(8), vt, 16);
            fb.call(dealloc, &[data, size, align], &[]);
            fb.jump(done, &[]);
            fb.switch_to_block(done);
            fb.ret(&[]);
            self.module.funcs[inner].body = Some(fb.finish());
            let layout = self.lay(ty)?;
            let mut fb = FunctionBuilder::new(&thin);
            let ptr = fb.block_params(fb.entry_block())[0];
            let data = fb.load(Type::Ptr, MemFlags::aligned(8), ptr, error_off as i32);
            let vt = fb.load(Type::Ptr, MemFlags::aligned(8), ptr, (error_off + 8) as i32);
            fb.call(inner, &[data, vt], &[]);
            let size = fb.iconst(Type::I64, layout.size as u128);
            let align = fb.iconst(Type::I64, layout.align as u128);
            fb.call(dealloc, &[ptr, size, align], &[]);
            fb.ret(&[]);
            self.module.funcs[outer].body = Some(fb.finish());
        }
        Ok((inner, outer))
    }

    pub(super) fn allocate_error_storage(&mut self, alloc: FuncId, size: Value, align: Value) -> Value {
        let ptr = self.b.call(alloc, &[size, align], &[Type::Ptr])[0];
        let null = self.b.iconst(Type::Ptr, 0);
        let failed = self.b.icmp(IntCC::Eq, ptr, null);
        let fail = self.b.create_block();
        let init = self.b.create_block();
        self.b.brif(failed, fail, &[], init, &[]);
        self.b.switch_to_block(fail);
        self.b.set_cold(fail);
        self.b.trap();
        self.b.switch_to_block(init);
        ptr
    }

    fn custom_io_error(&mut self, kind: Value, payload: (V, Ty), expr: u32) -> R<V> {
        let (ty, kind_off, kind_ty, error_off, boxed) = self.io_custom_layout(expr)?;
        let target = self.world.tys.arg(boxed, 0);
        let error = if self.world.tys.kind(payload.1) == K::Adt
            && self.world.lang_def("owned_box") == Some(self.world.tys.a(payload.1))
            && self.world.tys.arg(payload.1, 0) == target
        {
            payload.0
        } else {
            self.try_lower_into_box_dyn_error(payload.0, payload.1, boxed, target, expr)?
                .ok_or(Error::Unsupported("I/O error payload conversion", expr))?
        };
        let alloc = self
            .alloc_import("__rust_alloc")
            .ok_or(Error::Unsupported("I/O error allocation", expr))?;
        let layout = self.lay(ty)?;
        let size = self.b.iconst(Type::I64, layout.size as u128);
        let align = self.b.iconst(Type::I64, layout.align as u128);
        let ptr = self.allocate_error_storage(alloc, size, align);
        let kind_ptr = self.ptr_add(ptr, kind_off);
        self.store(Place::Mem(kind_ptr, None), V::Scalar(kind), kind_ty)?;
        let error_ptr = self.ptr_add(ptr, error_off);
        let reference = self.world.tys.reference(target, false);
        self.store(Place::Mem(error_ptr, None), error, reference)?;
        if self.world.lang_def("owned_box") != Some(self.world.tys.a(boxed)) {
            let (drop_off, _) = self
                .field_offset_by_name(ty, "error_drop")?
                .ok_or(Error::Unsupported("I/O error_drop", expr))?;
            let (outer_off, _) = self
                .field_offset_by_name(ty, "outer_drop")?
                .ok_or(Error::Unsupported("I/O outer_drop", expr))?;
            let (inner, outer) = self.io_error_drop_callbacks(ty, error_off, expr)?;
            let inner = self.b.func_addr(inner);
            let outer = self.b.func_addr(outer);
            self.b.store(MemFlags::aligned(8), inner, ptr, drop_off as i32);
            self.b.store(MemFlags::aligned(8), outer, ptr, outer_off as i32);
        }
        Ok(V::Scalar(self.ptr_add(ptr, 1)))
    }

    pub(super) fn simple_io_error(&mut self, name: &str, expr: u32) -> R<V> {
        let (_, kind) = self.io_error_kind(name, expr)?;
        Ok(self.simple_io_error_value(kind))
    }

    pub(super) fn simple_io_error_value(&mut self, kind: Value) -> V {
        let wide = if self.b.body.value_type(kind) == Type::I64 {
            kind
        } else {
            self.b.cast(CastOp::Zext, Type::I64, kind)
        };
        let shift = self.b.iconst(Type::I64, 32);
        let tag = self.b.iconst(Type::I64, 3);
        let high = self.b.binary(BinaryOp::Ishl, wide, shift);
        let raw = self.b.binary(BinaryOp::Bor, high, tag);
        V::Scalar(self.b.cast(CastOp::Bitcast, Type::Ptr, raw))
    }

    pub(super) fn io_error_interrupted(&mut self, addr: Value, ty: Ty, expr: u32) -> R<Value> {
        let (kind_ty, interrupted) = self.io_error_kind("Interrupted", expr)?;
        let recv_ty = self.world.tys.reference(ty, false);
        let args = [(V::Scalar(addr), recv_ty)];
        let Some(kind) = self.try_lower_std_fs_path_env_method("kind", &args, recv_ty, ty, kind_ty, expr)? else {
            return crate::unsupported("I/O error kind", expr);
        };
        let actual = self.scalar(kind, kind_ty)?;
        Ok(self.b.icmp(IntCC::Eq, actual, interrupted))
    }

    fn try_lower_std_fs_path_env_method(
        &mut self,
        name: &str,
        values: &[(V, Ty)],
        recv_ty: Ty,
        inner_ty: Ty,
        ret_ty: Ty,
        expr: u32,
    ) -> R<Option<V>> {
        if self.world.tys.kind(inner_ty) != K::Adt {
            return Ok(None);
        }
        let ipath = self.world.path(self.world.tys.a(inner_ty));
        if matches!(ipath.as_str(), "core::io::error::Error" | "std::io::error::Error")
            && name == "get_ref"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
            && let [reference] = *self.world.tys.args_of(ret_ty)
            && self.world.tys.kind(reference) == K::Ref
            && let Some(some) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "Some")
            && let Some(none) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "None")
        {
            let (_, _, _, error_off, boxed) = self.io_custom_layout(expr)?;
            if self.world.tys.inner(reference) != self.world.tys.arg(boxed, 0) {
                return crate::unsupported("I/O error borrowed payload", expr);
            }
            let addr = self.scalar(values[0].0, recv_ty)?;
            let raw = self.b.load(Type::I64, MemFlags::aligned(8), addr, 0);
            let mask = self.b.iconst(Type::I64, 3);
            let tag = self.b.binary(BinaryOp::Band, raw, mask);
            let one = self.b.iconst(Type::I64, 1);
            let custom = self.b.icmp(IntCC::Eq, tag, one);
            let present = self.b.create_block();
            let absent = self.b.create_block();
            let done = self.b.create_block();
            let dest = self.dest(ret_ty)?.ok_or(Error::Unsupported("I/O error reference layout", expr))?;
            self.b.brif(custom, present, &[], absent, &[]);
            self.b.switch_to_block(present);
            let base = self.b.binary(BinaryOp::Isub, raw, one);
            let ptr = self.b.cast(CastOp::Bitcast, Type::Ptr, base);
            let field = self.ptr_add(ptr, error_off);
            let borrowed = self.read(Place::Mem(field, None), reference)?;
            let value = self.construct(ret_ty, some, &[borrowed])?;
            self.store(dest, value, ret_ty)?;
            self.b.jump(done, &[]);
            self.b.switch_to_block(absent);
            let empty = self.construct(ret_ty, none, &[])?;
            self.store(dest, empty, ret_ty)?;
            self.b.jump(done, &[]);
            self.b.switch_to_block(done);
            return self.read(dest, ret_ty).map(Some);
        }
        if matches!(
            ipath.as_str(),
            "core::io::error::Error" | "alloc::io::error::Error" | "std::io::error::Error"
        ) && name == "kind"
            && values.len() == 1
        {
            let err_ptr = self.scalar(values[0].0, recv_ty)?;
            let raw_p = self.b.load(Type::Ptr, MemFlags::aligned(8), err_ptr, 0);
            let raw = self.b.cast(CastOp::Bitcast, Type::I64, raw_p);
            let mask3 = self.b.iconst(Type::I64, 3);
            let tag = self.b.binary(BinaryOp::Band, raw, mask3);
            let tag_simple = self.b.iconst(Type::I64, 3);
            let tag_custom = self.b.iconst(Type::I64, 1);
            let tag_os = self.b.iconst(Type::I64, 2);
            let sh32 = self.b.iconst(Type::I64, 32);
            let is_simple = self.b.icmp(IntCC::Eq, tag, tag_simple);
            let is_custom = self.b.icmp(IntCC::Eq, tag, tag_custom);
            let is_os = self.b.icmp(IntCC::Eq, tag, tag_os);
            let ek_lay = self.lay(ret_ty)?;
            let ek_ir = match ek_lay.size {
                1 => Type::I8,
                2 => Type::I16,
                4 => Type::I32,
                _ => Type::I64,
            };
            let out_var = self.b.declare_var(ek_ir);
            let simp_bb = self.b.create_block();
            let chk_cust_bb = self.b.create_block();
            let cust_bb = self.b.create_block();
            let chk_os_bb = self.b.create_block();
            let os_bb = self.b.create_block();
            let message_bb = self.b.create_block();
            let done_bb = self.b.create_block();
            self.b.brif(is_simple, simp_bb, &[], chk_cust_bb, &[]);

            self.b.switch_to_block(simp_bb);
            let hi = self.b.binary(BinaryOp::Ushr, raw, sh32);
            let kv = if ek_ir == Type::I64 {
                hi
            } else {
                self.b.cast(CastOp::Trunc, ek_ir, hi)
            };
            self.b.def_var(out_var, kv);
            self.b.jump(done_bb, &[]);

            self.b.switch_to_block(chk_cust_bb);
            self.b.brif(is_custom, cust_bb, &[], chk_os_bb, &[]);

            self.b.switch_to_block(cust_bb);
            let ptr_mask = self.b.iconst(Type::I64, !3u64 as u128);
            let c_addr_i = self.b.binary(BinaryOp::Band, raw, ptr_mask);
            let c_addr = self.b.cast(CastOp::Bitcast, Type::Ptr, c_addr_i);
            let (_, kind_off, _, _, _) = self.io_custom_layout(expr)?;
            let c_kv = self.b.load(ek_ir, MemFlags::aligned(1), c_addr, kind_off as i32);
            self.b.def_var(out_var, c_kv);
            self.b.jump(done_bb, &[]);

            self.b.switch_to_block(chk_os_bb);
            self.b.brif(is_os, os_bb, &[], message_bb, &[]);

            self.b.switch_to_block(os_bb);
            let Some(decode) = self.ensure_os_error_decoder(ret_ty, ek_ir) else {
                return crate::unsupported("sysroot OS error decoder", expr);
            };
            let hi = self.b.binary(BinaryOp::Ushr, raw, sh32);
            let code = self.b.cast(CastOp::Trunc, Type::I32, hi);
            let kind = self.b.call(decode, &[code], &[ek_ir])[0];
            self.b.def_var(out_var, kind);
            self.b.jump(done_bb, &[]);

            self.b.switch_to_block(message_bb);
            let Some(message_def) = self
                .world
                .ext_def_by_path("core::io::error::SimpleMessage")
                .or_else(|| self.world.ext_def_by_path("std::io::error::SimpleMessage"))
            else {
                return crate::unsupported("sysroot I/O error message", expr);
            };
            let message_ty = self.world.tys.adt(message_def, &[]);
            let Some((kind_off, kind_ty)) = self.field_offset_by_name(message_ty, "kind")? else {
                return crate::unsupported("sysroot I/O error message kind", expr);
            };
            if kind_ty != ret_ty {
                return crate::unsupported("sysroot I/O error message kind type", expr);
            }
            let kind = self.b.load(ek_ir, MemFlags::aligned(1), raw_p, kind_off as i32);
            self.b.def_var(out_var, kind);
            self.b.jump(done_bb, &[]);

            self.b.switch_to_block(done_bb);
            return Ok(Some(V::Scalar(self.b.use_var(out_var))));
        }
        if matches!(ipath.as_str(), "core::io::error::Error" | "std::io::error::Error")
            && name == "raw_os_error"
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty) == [Ty(K::I32 as u32)]
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
            && let Some(none_v) = self.adt_variant_by_name(opt_def, "None")
        {
            let err_ptr = self.scalar(values[0].0, recv_ty)?;
            let raw = self.b.load(Type::I64, MemFlags::aligned(8), err_ptr, 0);
            let mask = self.b.iconst(Type::I64, 3);
            let tag2 = self.b.iconst(Type::I64, 2);
            let tag = self.b.binary(BinaryOp::Band, raw, mask);
            let is_os = self.b.icmp(IntCC::Eq, tag, tag2);
            let dest = self.dest(ret_ty)?;
            let os_bb = self.b.create_block();
            let none_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.brif(is_os, os_bb, &[], none_bb, &[]);
            self.b.switch_to_block(os_bb);
            let sh32 = self.b.iconst(Type::I64, 32);
            let code64 = self.b.binary(BinaryOp::Ushr, raw, sh32);
            let code32 = self.b.cast(CastOp::Trunc, Type::I32, code64);
            let sv = self.construct(ret_ty, some_v, &[V::Scalar(code32)])?;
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
        if ipath == "std::path::Path" && values.len() == 2 {
            if name == "join"
                && let Some((p, l, drop_p)) = self.extract_as_bytes_arg(values[1], expr)?
                && let Some((mdef, _)) = self.world.ext_methods(inner_ty, "_join", true).first().copied()
            {
                let path_ref = self.world.tys.reference(inner_ty, false);
                if let Some(res) = self.call_std_non_generic_fn(mdef, &[values[0], (V::Pair(p, l), path_ref)], ret_ty, expr)? {
                    self.drop_temp_arg(drop_p)?;
                    return Ok(Some(res));
                }
            }
            if matches!(name, "with_extension" | "with_file_name")
                && let Some(os_adt) = self.world.path_def("std::ffi::os_str::OsStr")
                && let Some((p, l, drop_p)) = self.extract_as_bytes_arg(values[1], expr)?
            {
                let inner_name = if name == "with_extension" {
                    "_with_extension"
                } else {
                    "_with_file_name"
                };
                if let Some((mdef, _)) = self.world.ext_methods(inner_ty, inner_name, true).first().copied() {
                    let os_ty = self.world.tys.adt(os_adt, &[]);
                    let os_ref = self.world.tys.reference(os_ty, false);
                    if let Some(res) = self.call_std_non_generic_fn(mdef, &[values[0], (V::Pair(p, l), os_ref)], ret_ty, expr)? {
                        self.drop_temp_arg(drop_p)?;
                        return Ok(Some(res));
                    }
                }
            }
            if matches!(name, "starts_with" | "ends_with" | "strip_prefix")
                && let Some((p, l, drop_p)) = self.extract_as_bytes_arg(values[1], expr)?
            {
                let inner_name = match name {
                    "starts_with" => "_starts_with",
                    "ends_with" => "_ends_with",
                    _ => "_strip_prefix",
                };
                if let Some((mdef, _)) = self.world.ext_methods(inner_ty, inner_name, true).first().copied() {
                    let path_ref = self.world.tys.reference(inner_ty, false);
                    if let Some(res) = self.call_std_non_generic_fn(mdef, &[values[0], (V::Pair(p, l), path_ref)], ret_ty, expr)? {
                        self.drop_temp_arg(drop_p)?;
                        return Ok(Some(res));
                    }
                }
            }
        }
        if ipath == "std::fs::OpenOptions"
            && name == "open"
            && values.len() == 2
            && let Some(p_adt) = self.world.path_def("std::path::Path")
            && let Some((p, l, drop_p)) = self.extract_as_bytes_arg(values[1], expr)?
            && let Some((mdef, _)) = self.world.ext_methods(inner_ty, "_open", true).first().copied()
        {
            let p_adt_ty = self.world.tys.adt(p_adt, &[]);
            let path_ref = self.world.tys.reference(p_adt_ty, false);
            if let Some(res) = self.call_std_non_generic_fn(mdef, &[values[0], (V::Pair(p, l), path_ref)], ret_ty, expr)? {
                self.drop_temp_arg(drop_p)?;
                return Ok(Some(res));
            }
        }
        if ipath == "std::process::Command"
            && let Some(res) = self.try_lower_command_method(name, values, recv_ty, inner_ty, ret_ty, expr)?
        {
            return Ok(Some(res));
        }
        if ipath == "std::fs::File"
            && name == "set_modified"
            && values.len() == 2
            && self.world.tys.kind(values[1].1) == K::Adt
            && self.world.path_small(self.world.tys.a(values[1].1)) == "std::time::SystemTime"
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
            && self.world.tys.args_of(ret_ty).len() == 2
        {
            let res_def = self.world.tys.a(ret_ty);
            let err_ty = self.world.tys.arg(ret_ty, 1);
            if let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok")
                && let Some(err_v) = self.adt_variant_by_name(res_def, "Err")
                && self.lay(values[1].1)?.size == 16
            {
                let futimens_fn = self.ctx.get_or_declare_func(
                    self.module,
                    "futimens",
                    Signature::new(&[Type::I32, Type::Ptr], &[Type::I32]),
                    Linkage::Import,
                    Visibility::Default,
                );
                let file_p = self.scalar(values[0].0, recv_ty)?;
                let fd = self.b.load(Type::I32, MemFlags::aligned(4), file_p, 0);
                let tp = self.spill(values[1].0, values[1].1)?;
                let ta = self.place_addr(tp, values[1].1, expr)?;
                let sec = self.b.load(Type::I64, MemFlags::aligned(8), ta, 0);
                let nsec32 = self.b.load(Type::I32, MemFlags::aligned(4), ta, 8);
                let nsec64 = self.b.cast(CastOp::Zext, Type::I64, nsec32);
                let ts = self.slot(32, 8)?;
                let zero64 = self.b.iconst(Type::I64, 0);
                let utime_omit = self.b.iconst(Type::I64, 0x3fff_fffe);
                self.b.store(MemFlags::aligned(8), zero64, ts, 0);
                self.b.store(MemFlags::aligned(8), utime_omit, ts, 8);
                self.b.store(MemFlags::aligned(8), sec, ts, 16);
                self.b.store(MemFlags::aligned(8), nsec64, ts, 24);
                let rc = self.b.call(futimens_fn, &[fd, ts], &[Type::I32])[0];
                let zero32 = self.b.iconst(Type::I32, 0);
                let ok = self.b.icmp(IntCC::Eq, rc, zero32);
                let dest = self.dest(ret_ty)?;
                let ok_bb = self.b.create_block();
                let err_bb = self.b.create_block();
                let join = self.b.create_block();
                self.b.brif(ok, ok_bb, &[], err_bb, &[]);
                self.b.switch_to_block(ok_bb);
                let ov = self.construct(ret_ty, ok_v, &[V::Zst])?;
                if let Some(d) = dest {
                    self.store(d, ov, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(err_bb);
                if let Some(err_val) = self.emit_last_os_error(err_ty, expr)? {
                    let ev = self.construct(ret_ty, err_v, &[err_val])?;
                    if let Some(d) = dest {
                        self.store(d, ev, ret_ty)?;
                    }
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(join);
                return match dest {
                    Some(d) => self.read(d, ret_ty).map(Some),
                    None => Ok(Some(V::Zst)),
                };
            }
        }
        if ipath == "std::fs::File"
            && name == "read_exact_at"
            && values.len() == 3
            && self.world.tys.kind(values[1].1) == K::RefMut
            && self.world.tys.kind(self.world.tys.inner(values[1].1)) == K::Slice
            && self.world.tys.inner(self.world.tys.inner(values[1].1)) == Tys::U8
            && values[2].1 == Ty(K::U64 as u32)
            && let Some(file_ext) = self.world.path_def("std::os::unix::fs::FileExt")
            && let Some(method) = self.world.trait_method(file_ext, "read_at")
            && let Some((read_at, _)) = self.world.resolve_trait_call(method, &[inner_ty])
        {
            let offset = self.scalar(values[2].0, values[2].1)?;
            return self.emit_io_read_exact(values[0], values[1], Some((read_at, offset)), ret_ty, expr);
        }
        if ipath == "std::fs::File"
            && name == "write_all_at"
            && values.len() == 3
            && self.world.tys.kind(values[1].1).is_ref()
            && self.world.tys.kind(self.world.tys.inner(values[1].1)) == K::Slice
            && self.world.tys.inner(self.world.tys.inner(values[1].1)) == Tys::U8
            && values[2].1 == Ty(K::U64 as u32)
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.prelude_def("Result", true) == Some(self.world.tys.a(ret_ty))
        {
            let res_def = self.world.tys.a(ret_ty);
            let err_ty = self.world.tys.arg(ret_ty, 1);
            if let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok")
                && let Some(err_v) = self.adt_variant_by_name(res_def, "Err")
                && let Some(fext_trait) = self.world.path_def("std::os::unix::fs::FileExt")
                && let Some(wat_method) = self.world.trait_method(fext_trait, "write_at")
                && let Some((impl_fn, rlist)) = self.world.resolve_trait_call(wat_method, &[inner_ty])
            {
                let rargs = self.world.tys.tuple(&rlist);
                if !self.world.ext.def_src.contains_key(&impl_fn) || self.world.ext_mono(impl_fn, rargs).is_some() {
                    let wat_abi = self.abi_for(impl_fn, rargs, expr)?;
                    let bytes_sl = self.world.tys.slice(Tys::U8);
                    let bytes_ref = self.world.tys.reference(bytes_sl, false);
                    let wat_ret_ty = self.world.tys.adt(res_def, &[Tys::USIZE, err_ty]);
                    let (bptr, blen) = self.pair(values[1].0, values[1].1)?;
                    let off0 = self.scalar(values[2].0, Ty(K::U64 as u32))?;
                    let ptr_var = self.b.declare_var(Type::Ptr);
                    let rem_var = self.b.declare_var(Type::I64);
                    let off_var = self.b.declare_var(Type::I64);
                    self.b.def_var(ptr_var, bptr);
                    self.b.def_var(rem_var, blen);
                    self.b.def_var(off_var, off0);
                    let dest = self.dest(ret_ty)?;
                    let hdr = self.b.create_block();
                    let body = self.b.create_block();
                    let ok_bb = self.b.create_block();
                    let err_bb = self.b.create_block();
                    let done_ok = self.b.create_block();
                    let join = self.b.create_block();
                    let zero64 = self.b.iconst(Type::I64, 0);
                    self.b.jump(hdr, &[]);
                    self.b.switch_to_block(hdr);
                    let rem = self.b.use_var(rem_var);
                    let more = self.b.icmp(IntCC::Ne, rem, zero64);
                    self.b.brif(more, body, &[], done_ok, &[]);
                    self.b.switch_to_block(body);
                    let cp = self.b.use_var(ptr_var);
                    let coff = self.b.use_var(off_var);
                    let wr = self.call_args(
                        &wat_abi,
                        &[values[0], (V::Pair(cp, rem), bytes_ref), (V::Scalar(coff), Ty(K::U64 as u32))],
                        wat_ret_ty,
                    )?;
                    let wp = self.spill(wr, wat_ret_ty)?;
                    if let Some(is_ok) = self.variant_test(wp, wat_ret_ty, ok_v)? {
                        self.b.brif(is_ok, ok_bb, &[], err_bb, &[]);
                    } else {
                        self.b.jump(ok_bb, &[]);
                    }
                    self.b.switch_to_block(ok_bb);
                    let np = self.project_field_any(wp, wat_ret_ty, ok_v, 0, expr)?;
                    let nv = self.read(np, Tys::USIZE)?;
                    let n = self.scalar(nv, Tys::USIZE)?;
                    let is_z = self.b.icmp(IntCC::Eq, n, zero64);
                    let adv = self.b.create_block();
                    self.b.brif(is_z, done_ok, &[], adv, &[]);
                    self.b.switch_to_block(adv);
                    let np_p = self.b.cast(CastOp::Bitcast, Type::Ptr, n);
                    let nxt_p = self.b.binary(BinaryOp::Iadd, cp, np_p);
                    let nxt_r = self.b.binary(BinaryOp::Isub, rem, n);
                    let nxt_o = self.b.binary(BinaryOp::Iadd, coff, n);
                    self.b.def_var(ptr_var, nxt_p);
                    self.b.def_var(rem_var, nxt_r);
                    self.b.def_var(off_var, nxt_o);
                    self.b.jump(hdr, &[]);
                    self.b.switch_to_block(err_bb);
                    let ep = self.project_field_any(wp, wat_ret_ty, err_v, 0, expr)?;
                    let ev = self.read(ep, err_ty)?;
                    let er = self.construct(ret_ty, err_v, &[ev])?;
                    if let Some(d) = dest {
                        self.store(d, er, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(done_ok);
                    let ov = self.construct(ret_ty, ok_v, &[V::Zst])?;
                    if let Some(d) = dest {
                        self.store(d, ov, ret_ty)?;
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
        if matches!(
            ipath.as_str(),
            "std::sync::mpsc::Sender" | "std::sync::mpsc::SyncSender" | "std::sync::mpsc::Receiver"
        ) && let Some(res) = self.try_lower_mpsc_method(name, &ipath, values, recv_ty, inner_ty, ret_ty, expr)?
        {
            return Ok(Some(res));
        }
        if matches!(ipath.as_str(), "std::panic::PanicHookInfo" | "core::panic::panic_info::PanicInfo") && values.len() == 1 {
            if name == "location"
                && self.world.tys.kind(ret_ty) == K::Adt
                && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
                && let Some((loc_off, loc_fty)) = self.field_offset_by_name(inner_ty, "location")?
            {
                let base = self.scalar(values[0].0, recv_ty)?;
                let lp = self.ptr_add(base, loc_off);
                if loc_fty == ret_ty {
                    return self.read(Place::Mem(lp, None), ret_ty).map(Some);
                }
                if self.world.tys.kind(loc_fty).is_ref()
                    && let Some(some_v) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "Some")
                {
                    let lv = self.b.load(Type::Ptr, MemFlags::aligned(8), lp, 0);
                    return self.construct(ret_ty, some_v, &[V::Scalar(lv)]).map(Some);
                }
            }
            if name == "payload"
                && self.world.tys.kind(ret_ty).is_ref()
                && let Some((pay_off, pay_fty)) = self.field_offset_by_name(inner_ty, "payload")?
            {
                let base = self.scalar(values[0].0, recv_ty)?;
                let pp = self.ptr_add(base, pay_off);
                return self.read(Place::Mem(pp, None), pay_fty).map(Some);
            }
        }
        if ipath.ends_with("::WaitTimeoutResult") && name == "timed_out" && values.len() == 1 && ret_ty == Tys::BOOL {
            let p = self.scalar(values[0].0, recv_ty)?;
            let v = self.b.load(Type::I8, MemFlags::aligned(1), p, 0);
            return Ok(Some(V::Scalar(v)));
        }
        if matches!(ipath.as_str(), "std::ffi::os_str::OsStr" | "std::path::Path") && values.len() == 1 {
            if matches!(name, "as_encoded_bytes" | "as_os_str" | "as_bytes") && self.world.tys.kind(ret_ty).is_ref() {
                let (p, l) = self.pair(values[0].0, recv_ty)?;
                return Ok(Some(V::Pair(p, l)));
            }
            if name == "len" && ret_ty == Tys::USIZE {
                let (_, l) = self.pair(values[0].0, recv_ty)?;
                return Ok(Some(V::Scalar(l)));
            }
            if name == "is_empty" && ret_ty == Tys::BOOL {
                let (_, l) = self.pair(values[0].0, recv_ty)?;
                let z = self.b.iconst(Type::I64, 0);
                return Ok(Some(V::Scalar(self.b.icmp(IntCC::Eq, l, z))));
            }
            if name == "to_str"
                && self.world.tys.kind(ret_ty) == K::Adt
                && self.world.prelude_def("Option", true) == Some(self.world.tys.a(ret_ty))
                && let Some(some_v) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "Some")
                && let Some(none_v) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "None")
                && let Some(from_utf8) = self
                    .world
                    .path_def("core::str::from_utf8")
                    .or_else(|| self.world.path_def("core::str::converts::from_utf8"))
                && let Some(res_def) = self.world.prelude_def("Result", true)
                && let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok")
                && let Some(ue_def) = self
                    .world
                    .path_def("core::str::Utf8Error")
                    .or_else(|| self.world.path_def("core::str::error::Utf8Error"))
            {
                let (p, l) = self.pair(values[0].0, recv_ty)?;
                let bytes_sl = self.world.tys.slice(Tys::U8);
                let bytes_ref = self.world.tys.reference(bytes_sl, false);
                let str_ref = self.world.tys.reference(Tys::STR, false);
                let ue_ty = self.world.tys.adt(ue_def, &[]);
                let res_ty = self.world.tys.adt(res_def, &[str_ref, ue_ty]);
                if let Some(rv) = self.call_std_non_generic_fn(from_utf8, &[(V::Pair(p, l), bytes_ref)], res_ty, expr)? {
                    let rp = self.spill(rv, res_ty)?;
                    let dest = self.dest(ret_ty)?;
                    let ok_bb = self.b.create_block();
                    let err_bb = self.b.create_block();
                    let join = self.b.create_block();
                    if let Some(c) = self.variant_test(rp, res_ty, ok_v)? {
                        self.b.brif(c, ok_bb, &[], err_bb, &[]);
                    } else {
                        self.b.jump(ok_bb, &[]);
                    }
                    self.b.switch_to_block(ok_bb);
                    let sv = self.construct(ret_ty, some_v, &[V::Pair(p, l)])?;
                    if let Some(d) = dest {
                        self.store(d, sv, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                    self.b.switch_to_block(err_bb);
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
        if ipath == "std::path::PathBuf"
            && name == "as_os_str"
            && values.len() == 1
            && self.world.tys.kind(ret_ty).is_ref()
            && let Some((p_off, os_ty)) = self.field_offset_by_name(inner_ty, "inner")?
            && let Some((in1_off, buf_ty)) = self.field_offset_by_name(os_ty, "inner")?
            && let Some((in2_off, vec_ty)) = self.field_offset_by_name(buf_ty, "inner")?
            && let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(vec_ty)?
        {
            let pb_ptr = self.scalar(values[0].0, recv_ty)?;
            let vec_ptr = self.ptr_add(pb_ptr, p_off + in1_off + in2_off);
            let p = self.b.load(Type::Ptr, MemFlags::aligned(8), vec_ptr, ptr_off as i32);
            let l = self.b.load(Type::I64, MemFlags::aligned(8), vec_ptr, len_off as i32);
            return Ok(Some(V::Pair(p, l)));
        }
        if ipath == "std::ffi::os_str::OsString"
            && name == "as_os_str"
            && values.len() == 1
            && self.world.tys.kind(ret_ty).is_ref()
            && let Some((in1_off, buf_ty)) = self.field_offset_by_name(inner_ty, "inner")?
            && let Some((in2_off, vec_ty)) = self.field_offset_by_name(buf_ty, "inner")?
            && let Some((ptr_off, _, len_off, _)) = self.vec_field_offsets(vec_ty)?
        {
            let os_ptr = self.scalar(values[0].0, recv_ty)?;
            let vec_ptr = self.ptr_add(os_ptr, in1_off + in2_off);
            let p = self.b.load(Type::Ptr, MemFlags::aligned(8), vec_ptr, ptr_off as i32);
            let l = self.b.load(Type::I64, MemFlags::aligned(8), vec_ptr, len_off as i32);
            return Ok(Some(V::Pair(p, l)));
        }
        if ipath == "std::path::PathBuf"
            && name == "push"
            && values.len() == 2
            && ret_ty == Tys::UNIT
            && let Some((p, l, drop_p)) = self.extract_as_bytes_arg(values[1], expr)?
            && let Some((p_off, os_ty)) = self.field_offset_by_name(inner_ty, "inner")?
            && let Some((in1_off, buf_ty)) = self.field_offset_by_name(os_ty, "inner")?
            && let Some((in2_off, vec_ty)) = self.field_offset_by_name(buf_ty, "inner")?
            && let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(vec_ty)?
            && elem_ty == Tys::U8
        {
            let pb_ptr = self.scalar(values[0].0, recv_ty)?;
            let vec_ptr = self.ptr_add(pb_ptr, p_off + in1_off + in2_off);
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let slash = self.b.iconst(Type::I8, b'/' as u128);
            let has_rhs = self.b.icmp(IntCC::Ne, l, zero64);
            let check_abs = self.b.create_block();
            let do_abs = self.b.create_block();
            let check_sep = self.b.create_block();
            let check_last = self.b.create_block();
            let add_sep = self.b.create_block();
            let do_ext = self.b.create_block();
            let done_bb = self.b.create_block();
            self.b.brif(has_rhs, check_abs, &[], done_bb, &[]);

            self.b.switch_to_block(check_abs);
            let first_b = self.b.load(Type::I8, MemFlags::aligned(1), p, 0);
            let is_abs = self.b.icmp(IntCC::Eq, first_b, slash);
            self.b.brif(is_abs, do_abs, &[], check_sep, &[]);

            self.b.switch_to_block(do_abs);
            self.b.store(MemFlags::aligned(8), zero64, vec_ptr, len_off as i32);
            self.b.jump(do_ext, &[]);

            self.b.switch_to_block(check_sep);
            let cur_len = self.b.load(Type::I64, MemFlags::aligned(8), vec_ptr, len_off as i32);
            let non_empty = self.b.icmp(IntCC::Ne, cur_len, zero64);
            self.b.brif(non_empty, check_last, &[], do_ext, &[]);

            self.b.switch_to_block(check_last);
            let cur_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vec_ptr, ptr_off as i32);
            let last_idx = self.b.binary(BinaryOp::Isub, cur_len, one64);
            let last_off = self.b.cast(CastOp::Bitcast, Type::Ptr, last_idx);
            let last_p = self.b.binary(BinaryOp::Iadd, cur_ptr, last_off);
            let last_b = self.b.load(Type::I8, MemFlags::aligned(1), last_p, 0);
            let needs_sep = self.b.icmp(IntCC::Ne, last_b, slash);
            self.b.brif(needs_sep, add_sep, &[], do_ext, &[]);

            self.b.switch_to_block(add_sep);
            let slash_data = self.data(vec![b'/']);
            let slash_ptr = self.b.data_addr(slash_data, 0);
            self.emit_vec_extend_bytes(vec_ptr, ptr_off, cap_off, len_off, slash_ptr, one64)?;
            self.b.jump(do_ext, &[]);

            self.b.switch_to_block(do_ext);
            self.emit_vec_extend_bytes(vec_ptr, ptr_off, cap_off, len_off, p, l)?;
            self.b.jump(done_bb, &[]);

            self.b.switch_to_block(done_bb);
            self.drop_temp_arg(drop_p)?;
            return Ok(Some(V::Zst));
        }
        if ipath == "std::ffi::os_str::OsString"
            && name == "push"
            && values.len() == 2
            && ret_ty == Tys::UNIT
            && let Some((p, l, drop_p)) = self.extract_as_bytes_arg(values[1], expr)?
            && let Some((in1_off, buf_ty)) = self.field_offset_by_name(inner_ty, "inner")?
            && let Some((in2_off, vec_ty)) = self.field_offset_by_name(buf_ty, "inner")?
            && let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(vec_ty)?
            && elem_ty == Tys::U8
        {
            let os_ptr = self.scalar(values[0].0, recv_ty)?;
            let vec_ptr = self.ptr_add(os_ptr, in1_off + in2_off);
            self.emit_vec_extend_bytes(vec_ptr, ptr_off, cap_off, len_off, p, l)?;
            self.drop_temp_arg(drop_p)?;
            return Ok(Some(V::Zst));
        }
        Ok(None)
    }

    pub(super) fn emit_vec_extend_bytes(
        &mut self,
        vec_ptr: Value,
        ptr_off: u64,
        cap_off: u64,
        len_off: u64,
        src_ptr: Value,
        src_len: Value,
    ) -> R<()> {
        let Some(alloc_fn) = self.alloc_import("__rust_alloc") else {
            return Ok(());
        };
        let Some(realloc_fn) = self.alloc_import("__rust_realloc") else {
            return Ok(());
        };
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let two64 = self.b.iconst(Type::I64, 2);
        let has_src = self.b.icmp(IntCC::Ne, src_len, zero64);
        let work_bb = self.b.create_block();
        let grow_bb = self.b.create_block();
        let fresh_bb = self.b.create_block();
        let realloc_bb = self.b.create_block();
        let copy_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(has_src, work_bb, &[], done_bb, &[]);

        self.b.switch_to_block(work_bb);
        let cur_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vec_ptr, ptr_off as i32);
        let cur_cap = self.b.load(Type::I64, MemFlags::aligned(8), vec_ptr, cap_off as i32);
        let cur_len = self.b.load(Type::I64, MemFlags::aligned(8), vec_ptr, len_off as i32);
        let new_len = self.b.binary(BinaryOp::Iadd, cur_len, src_len);
        let need_grow = self.b.icmp(IntCC::Ugt, new_len, cur_cap);
        self.b.brif(need_grow, grow_bb, &[], copy_bb, &[]);

        self.b.switch_to_block(grow_bb);
        let doubled = self.b.binary(BinaryOp::Imul, cur_cap, two64);
        let gt_dbl = self.b.icmp(IntCC::Ugt, new_len, doubled);
        let new_cap = self.b.select(gt_dbl, new_len, doubled);
        let cap_zero = self.b.icmp(IntCC::Eq, cur_cap, zero64);
        self.b.brif(cap_zero, fresh_bb, &[], realloc_bb, &[]);

        self.b.switch_to_block(fresh_bb);
        let fp = self.b.call(alloc_fn, &[new_cap, one64], &[Type::Ptr])[0];
        self.b.store(MemFlags::aligned(8), fp, vec_ptr, ptr_off as i32);
        self.b.store(MemFlags::aligned(8), new_cap, vec_ptr, cap_off as i32);
        self.b.jump(copy_bb, &[]);

        self.b.switch_to_block(realloc_bb);
        let rp = self.b.call(realloc_fn, &[cur_ptr, cur_cap, one64, new_cap], &[Type::Ptr])[0];
        self.b.store(MemFlags::aligned(8), rp, vec_ptr, ptr_off as i32);
        self.b.store(MemFlags::aligned(8), new_cap, vec_ptr, cap_off as i32);
        self.b.jump(copy_bb, &[]);

        self.b.switch_to_block(copy_bb);
        let dst_base = self.b.load(Type::Ptr, MemFlags::aligned(8), vec_ptr, ptr_off as i32);
        let cur_len_p = self.b.cast(CastOp::Bitcast, Type::Ptr, cur_len);
        let dst = self.b.binary(BinaryOp::Iadd, dst_base, cur_len_p);
        self.b.memcpy(dst, src_ptr, src_len);
        self.b.store(MemFlags::aligned(8), new_len, vec_ptr, len_off as i32);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_open_file_via_options(
        &mut self,
        oo_adt: u32,
        p_adt: u32,
        pp: Value,
        pl: Value,
        is_create: bool,
        file_res_ty: Ty,
        expr: u32,
    ) -> R<Option<V>> {
        let path_ty = self.world.tys.adt(p_adt, &[]);
        let path_ref = self.world.tys.reference(path_ty, false);
        let oo_ty = self.world.tys.adt(oo_adt, &[]);
        let oo_ref = self.world.tys.reference(oo_ty, false);
        let Some((open_def, _)) = self.world.ext_methods(oo_ty, "_open", true).first().copied() else {
            return Ok(None);
        };
        self.world.load_adt(oo_adt);
        let (oo_flay, oo_ftys) = self.field_layout(oo_ty, NONE)?;
        if oo_ftys.is_empty() {
            return Ok(None);
        }
        let sys_oo_off = oo_flay.offsets[0];
        let sys_oo_ty = oo_ftys[0];
        let Some((read_rel, _)) = self.field_offset_by_name(sys_oo_ty, "read")? else {
            return Ok(None);
        };
        let Some((write_rel, _)) = self.field_offset_by_name(sys_oo_ty, "write")? else {
            return Ok(None);
        };
        let Some((trunc_rel, _)) = self.field_offset_by_name(sys_oo_ty, "truncate")? else {
            return Ok(None);
        };
        let Some((create_rel, _)) = self.field_offset_by_name(sys_oo_ty, "create")? else {
            return Ok(None);
        };
        let Some((mode_rel, _)) = self.field_offset_by_name(sys_oo_ty, "mode")? else {
            return Ok(None);
        };
        let oo_lay = self.lay(oo_ty)?;
        let oo_a = self.slot(oo_lay.size.max(1), oo_lay.align.max(1))?;
        let zero8 = self.b.iconst(Type::I8, 0);
        let one8 = self.b.iconst(Type::I8, 1);
        let sz_v = self.b.iconst(Type::I64, oo_lay.size.max(1) as u128);
        self.b.memset(oo_a, zero8, sz_v);
        let mode_v = self.b.iconst(Type::I32, 0o666);
        self.b.store(MemFlags::aligned(4), mode_v, oo_a, (sys_oo_off + mode_rel) as i32);
        if !is_create {
            self.b.store(MemFlags::aligned(1), one8, oo_a, (sys_oo_off + read_rel) as i32);
        } else {
            self.b.store(MemFlags::aligned(1), one8, oo_a, (sys_oo_off + write_rel) as i32);
            self.b.store(MemFlags::aligned(1), one8, oo_a, (sys_oo_off + create_rel) as i32);
            self.b.store(MemFlags::aligned(1), one8, oo_a, (sys_oo_off + trunc_rel) as i32);
        }
        self.call_std_non_generic_fn(
            open_def,
            &[(V::Scalar(oo_a), oo_ref), (V::Pair(pp, pl), path_ref)],
            file_res_ty,
            expr,
        )
    }

    pub(super) fn emit_last_os_error(&mut self, _err_ty: Ty, _expr: u32) -> R<Option<V>> {
        let errno_sym = if cfg!(target_os = "macos") { "__error" } else { "__errno_location" };
        let sig = Signature {
            params: vec![],
            returns: vec![AbiParam::new(Type::Ptr)],
            call_conv: CallConv::C,
            variadic: None,
        };
        let errno_fn = self
            .ctx
            .get_or_declare_func(self.module, errno_sym, sig, Linkage::Import, Visibility::Default);
        let ep = self.b.call(errno_fn, &[], &[Type::Ptr])[0];
        let code32 = self.b.load(Type::I32, MemFlags::aligned(4), ep, 0);
        let code64 = self.b.cast(CastOp::Zext, Type::I64, code32);
        let sh32 = self.b.iconst(Type::I64, 32);
        let tag2 = self.b.iconst(Type::I64, 2);
        let shifted = self.b.binary(BinaryOp::Ishl, code64, sh32);
        let tagged = self.b.binary(BinaryOp::Bor, shifted, tag2);
        let ptr = self.b.cast(CastOp::Bitcast, Type::Ptr, tagged);
        Ok(Some(V::Scalar(ptr)))
    }

    fn emit_posix_fs_lstat(&mut self, p: Value, l: Value, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let Some(res_def) = self.world.prelude_def("Result", true) else {
            return Ok(None);
        };
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.tys.a(ret_ty) != res_def || self.world.tys.args_of(ret_ty).len() != 2 {
            return Ok(None);
        }
        let meta_ty = self.world.tys.arg(ret_ty, 0);
        let err_ty = self.world.tys.arg(ret_ty, 1);
        if self.world.tys.kind(meta_ty) != K::Adt || !self.world.path_eq(self.world.tys.a(meta_ty), "std::fs::Metadata") {
            return Ok(None);
        }
        let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
            return Ok(None);
        };
        let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
            return Ok(None);
        };
        let Some((alloc_fn, dealloc_fn)) = self.alloc_import("__rust_alloc").zip(self.alloc_import("__rust_dealloc")) else {
            return Ok(None);
        };
        let mut stat_off = 0u64;
        let mut cur_ty = meta_ty;
        let mut found_stat = false;
        for _ in 0..6 {
            if self.field_offset_by_name(cur_ty, "st_mode")?.is_some() {
                found_stat = true;
                break;
            }
            if self.world.tys.kind(cur_ty) != K::Adt {
                break;
            }
            let adt = self.world.tys.a(cur_ty);
            self.world.load_adt(adt);
            let (fl, ftys) = self.field_layout(cur_ty, NONE)?;
            if ftys.is_empty() {
                break;
            }
            stat_off += fl.offsets[0];
            cur_ty = ftys[0];
        }
        if !found_stat {
            return Ok(None);
        }
        let meta_lay = self.lay(meta_ty)?;
        let meta_slot = self.slot(meta_lay.size.max(144), meta_lay.align.max(8))?;
        let zero8 = self.b.iconst(Type::I8, 0);
        let zero32 = self.b.iconst(Type::I32, 0);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let msz = self.b.iconst(Type::I64, meta_lay.size.max(144) as u128);
        self.b.memset(meta_slot, zero8, msz);
        let stat_ptr = self.ptr_add(meta_slot, stat_off);

        let buf_sz = self.b.binary(BinaryOp::Iadd, l, one64);
        let buf = self.b.call(alloc_fn, &[buf_sz, one64], &[Type::Ptr])[0];
        let has_b = self.b.icmp(IntCC::Ne, l, zero64);
        let cp_bb = self.b.create_block();
        let run_bb = self.b.create_block();
        self.b.brif(has_b, cp_bb, &[], run_bb, &[]);
        self.b.switch_to_block(cp_bb);
        self.b.memcpy(buf, p, l);
        self.b.jump(run_bb, &[]);
        self.b.switch_to_block(run_bb);
        let lp = self.b.cast(CastOp::Bitcast, Type::Ptr, l);
        let nul_at = self.b.binary(BinaryOp::Iadd, buf, lp);
        self.b.store(MemFlags::aligned(1), zero8, nul_at, 0);

        let lstat_fn = self.ctx.get_or_declare_func(
            self.module,
            "lstat",
            Signature::new(&[Type::Ptr, Type::Ptr], &[Type::I32]),
            Linkage::Import,
            Visibility::Default,
        );
        let rc = self.b.call(lstat_fn, &[buf, stat_ptr], &[Type::I32])[0];
        self.b.call(dealloc_fn, &[buf, buf_sz, one64], &[]);

        let dest = self.dest(ret_ty)?;
        let ok = self.b.icmp(IntCC::Eq, rc, zero32);
        let ok_bb = self.b.create_block();
        let err_bb = self.b.create_block();
        let join = self.b.create_block();
        self.b.brif(ok, ok_bb, &[], err_bb, &[]);

        self.b.switch_to_block(ok_bb);
        let mv = self.canonical_owned(meta_slot, meta_ty)?;
        let ov = self.construct(ret_ty, ok_v, &[mv])?;
        if let Some(d) = dest {
            self.store(d, ov, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(err_bb);
        let Some(err_val) = self.emit_last_os_error(err_ty, expr)? else {
            return Ok(None);
        };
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

    fn emit_posix_path_absolute(&mut self, p: Value, l: Value, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let Some(res_def) = self.world.prelude_def("Result", true) else {
            return Ok(None);
        };
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.tys.a(ret_ty) != res_def || self.world.tys.args_of(ret_ty).len() != 2 {
            return Ok(None);
        }
        let pb_ty = self.world.tys.arg(ret_ty, 0);
        let err_ty = self.world.tys.arg(ret_ty, 1);
        let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(pb_ty)? else {
            return Ok(None);
        };
        if elem_ty != Tys::U8 {
            return Ok(None);
        }
        let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
            return Ok(None);
        };
        let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
            return Ok(None);
        };
        if self.alloc_import("__rust_alloc").is_none() || self.alloc_import("__rust_realloc").is_none() {
            return Ok(None);
        }
        let dest = self.dest(ret_ty)?;
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let slash8 = self.b.iconst(Type::I8, b'/' as u128);
        let non_empty = self.b.icmp(IntCC::Ne, l, zero64);
        let chk_abs_bb = self.b.create_block();
        let abs_bb = self.b.create_block();
        let rel_bb = self.b.create_block();
        let rel_ok_bb = self.b.create_block();
        let err_bb = self.b.create_block();
        let join = self.b.create_block();
        self.b.brif(non_empty, chk_abs_bb, &[], rel_bb, &[]);

        self.b.switch_to_block(chk_abs_bb);
        let b0 = self.b.load(Type::I8, MemFlags::aligned(1), p, 0);
        let is_abs = self.b.icmp(IntCC::Eq, b0, slash8);
        self.b.brif(is_abs, abs_bb, &[], rel_bb, &[]);

        self.b.switch_to_block(abs_bb);
        let Some(abs_pb) = self.alloc_vec_from_slice(p, l, pb_ty, expr)? else {
            return Ok(None);
        };
        let ov_abs = self.construct(ret_ty, ok_v, &[abs_pb])?;
        if let Some(d) = dest {
            self.store(d, ov_abs, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(rel_bb);
        let cwd_buf = self.slot(4096, 8)?;
        let cwd_cap = self.b.iconst(Type::I64, 4096);
        let getcwd_fn = self.ctx.get_or_declare_func(
            self.module,
            "getcwd",
            Signature::new(&[Type::Ptr, Type::I64], &[Type::Ptr]),
            Linkage::Import,
            Visibility::Default,
        );
        let gres = self.b.call(getcwd_fn, &[cwd_buf, cwd_cap], &[Type::Ptr])[0];
        let null_p = self.b.iconst(Type::Ptr, 0);
        let cwd_ok = self.b.icmp(IntCC::Ne, gres, null_p);
        self.b.brif(cwd_ok, rel_ok_bb, &[], err_bb, &[]);

        self.b.switch_to_block(rel_ok_bb);
        let strlen_fn = self.ctx.get_or_declare_func(
            self.module,
            "strlen",
            Signature::new(&[Type::Ptr], &[Type::I64]),
            Linkage::Import,
            Visibility::Default,
        );
        let cwd_len = self.b.call(strlen_fn, &[cwd_buf], &[Type::I64])[0];
        let Some(rel_pb) = self.alloc_vec_from_slice(cwd_buf, cwd_len, pb_ty, expr)? else {
            return Ok(None);
        };
        let pb_place = self.spill(rel_pb, pb_ty)?;
        let pb_addr = self.place_addr(pb_place, pb_ty, expr)?;
        let add_rel_bb = self.b.create_block();
        let finish_rel_bb = self.b.create_block();
        let has_rel = self.b.icmp(IntCC::Ne, l, zero64);
        self.b.brif(has_rel, add_rel_bb, &[], finish_rel_bb, &[]);

        self.b.switch_to_block(add_rel_bb);
        let extra = self.b.binary(BinaryOp::Iadd, l, one64);
        let _ = self.emit_vec_grow(pb_addr, ptr_off, cap_off, len_off, Tys::U8, extra)?;
        let bp = self.b.load(Type::Ptr, MemFlags::aligned(8), pb_addr, ptr_off as i32);
        let bl = self.b.load(Type::I64, MemFlags::aligned(8), pb_addr, len_off as i32);
        let bl_p = self.b.cast(CastOp::Bitcast, Type::Ptr, bl);
        let slash_at = self.b.binary(BinaryOp::Iadd, bp, bl_p);
        self.b.store(MemFlags::aligned(1), slash8, slash_at, 0);
        let one_p = self.b.iconst(Type::Ptr, 1);
        let copy_at = self.b.binary(BinaryOp::Iadd, slash_at, one_p);
        self.b.memcpy(copy_at, p, l);
        let new_bl = self.b.binary(BinaryOp::Iadd, bl, extra);
        self.b.store(MemFlags::aligned(8), new_bl, pb_addr, len_off as i32);
        self.b.jump(finish_rel_bb, &[]);

        self.b.switch_to_block(finish_rel_bb);
        let final_pb = self.canonical_owned(pb_addr, pb_ty)?;
        let ov_rel = self.construct(ret_ty, ok_v, &[final_pb])?;
        if let Some(d) = dest {
            self.store(d, ov_rel, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(err_bb);
        let Some(err_val) = self.emit_last_os_error(err_ty, expr)? else {
            return Ok(None);
        };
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

    fn emit_posix_env_join_paths(&mut self, arg: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let Some(res_def) = self.world.prelude_def("Result", true) else {
            return Ok(None);
        };
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.tys.a(ret_ty) != res_def || self.world.tys.args_of(ret_ty).len() != 2 {
            return Ok(None);
        }
        let os_ty = self.world.tys.arg(ret_ty, 0);
        let err_ty = self.world.tys.arg(ret_ty, 1);
        let Some((ptr_off, cap_off, len_off, elem_ty)) = self.vec_field_offsets(os_ty)? else {
            return Ok(None);
        };
        if elem_ty != Tys::U8 {
            return Ok(None);
        }
        let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
            return Ok(None);
        };
        let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
            return Ok(None);
        };
        if self.alloc_import("__rust_alloc").is_none() || self.alloc_import("__rust_realloc").is_none() {
            return Ok(None);
        }
        let arg_ty = arg.1;
        let Some((vptr_off, _, vlen_off, velem_ty)) = self.vec_field_offsets(arg_ty)? else {
            return Ok(None);
        };
        let velem_lay = self.lay(velem_ty)?;
        let src_place = self.spill(arg.0, arg_ty)?;
        let src_addr = self.place_addr(src_place, arg_ty, expr)?;
        let vptr = self.b.load(Type::Ptr, MemFlags::aligned(8), src_addr, vptr_off as i32);
        let vlen = self.b.load(Type::I64, MemFlags::aligned(8), src_addr, vlen_off as i32);

        let os_lay = self.lay(os_ty)?;
        let out_slot = self.slot(os_lay.size.max(1), os_lay.align.max(1))?;
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let dangling = self.b.iconst(Type::Ptr, 1);
        self.b.store(MemFlags::aligned(8), dangling, out_slot, ptr_off as i32);
        self.b.store(MemFlags::aligned(8), zero64, out_slot, cap_off as i32);
        self.b.store(MemFlags::aligned(8), zero64, out_slot, len_off as i32);

        let dest = self.dest(ret_ty)?;
        let colon = self.b.iconst(Type::I8, b':' as u128);
        let idx_var = self.b.declare_var(Type::I64);
        self.b.def_var(idx_var, zero64);
        let hdr = self.b.create_block();
        let body = self.b.create_block();
        let scan_hdr = self.b.create_block();
        let scan_body = self.b.create_block();
        let append_bb = self.b.create_block();
        let sep_bb = self.b.create_block();
        let copy_bb = self.b.create_block();
        let ok_bb = self.b.create_block();
        let err_bb = self.b.create_block();
        let join = self.b.create_block();
        self.b.jump(hdr, &[]);

        self.b.switch_to_block(hdr);
        let idx = self.b.use_var(idx_var);
        let more = self.b.icmp(IntCC::Ult, idx, vlen);
        self.b.brif(more, body, &[], ok_bb, &[]);

        self.b.switch_to_block(body);
        let ves = self.b.iconst(Type::I64, velem_lay.size as u128);
        let eoff = self.b.binary(BinaryOp::Imul, idx, ves);
        let eoff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, eoff);
        let el_addr = self.b.binary(BinaryOp::Iadd, vptr, eoff_p);
        let el_ref_ty = self.world.tys.reference(velem_ty, false);
        let Some((bp, bl, drop_b)) = self.extract_as_bytes_arg((V::Scalar(el_addr), el_ref_ty), expr)? else {
            return Ok(None);
        };
        let si_var = self.b.declare_var(Type::I64);
        self.b.def_var(si_var, zero64);
        self.b.jump(scan_hdr, &[]);

        self.b.switch_to_block(scan_hdr);
        let si = self.b.use_var(si_var);
        let smore = self.b.icmp(IntCC::Ult, si, bl);
        self.b.brif(smore, scan_body, &[], append_bb, &[]);

        self.b.switch_to_block(scan_body);
        let si_p = self.b.cast(CastOp::Bitcast, Type::Ptr, si);
        let b_at = self.b.binary(BinaryOp::Iadd, bp, si_p);
        let ch = self.b.load(Type::I8, MemFlags::aligned(1), b_at, 0);
        let is_colon = self.b.icmp(IntCC::Eq, ch, colon);
        let next_si = self.b.binary(BinaryOp::Iadd, si, one64);
        self.b.def_var(si_var, next_si);
        self.b.brif(is_colon, err_bb, &[], scan_hdr, &[]);

        self.b.switch_to_block(append_bb);
        let need_sep = self.b.icmp(IntCC::Ne, idx, zero64);
        self.b.brif(need_sep, sep_bb, &[], copy_bb, &[]);

        self.b.switch_to_block(sep_bb);
        let _ = self.emit_vec_grow(out_slot, ptr_off, cap_off, len_off, Tys::U8, one64)?;
        let op1 = self.b.load(Type::Ptr, MemFlags::aligned(8), out_slot, ptr_off as i32);
        let ol1 = self.b.load(Type::I64, MemFlags::aligned(8), out_slot, len_off as i32);
        let ol1_p = self.b.cast(CastOp::Bitcast, Type::Ptr, ol1);
        let dst1 = self.b.binary(BinaryOp::Iadd, op1, ol1_p);
        self.b.store(MemFlags::aligned(1), colon, dst1, 0);
        let nl1 = self.b.binary(BinaryOp::Iadd, ol1, one64);
        self.b.store(MemFlags::aligned(8), nl1, out_slot, len_off as i32);
        self.b.jump(copy_bb, &[]);

        self.b.switch_to_block(copy_bb);
        let _ = self.emit_vec_grow(out_slot, ptr_off, cap_off, len_off, Tys::U8, bl)?;
        let op2 = self.b.load(Type::Ptr, MemFlags::aligned(8), out_slot, ptr_off as i32);
        let ol2 = self.b.load(Type::I64, MemFlags::aligned(8), out_slot, len_off as i32);
        let ol2_p = self.b.cast(CastOp::Bitcast, Type::Ptr, ol2);
        let dst2 = self.b.binary(BinaryOp::Iadd, op2, ol2_p);
        let has_bl = self.b.icmp(IntCC::Ne, bl, zero64);
        let do_cp = self.b.create_block();
        let after_cp = self.b.create_block();
        self.b.brif(has_bl, do_cp, &[], after_cp, &[]);
        self.b.switch_to_block(do_cp);
        self.b.memcpy(dst2, bp, bl);
        self.b.jump(after_cp, &[]);
        self.b.switch_to_block(after_cp);
        let nl2 = self.b.binary(BinaryOp::Iadd, ol2, bl);
        self.b.store(MemFlags::aligned(8), nl2, out_slot, len_off as i32);
        self.drop_temp_arg(drop_b)?;
        let next_idx = self.b.binary(BinaryOp::Iadd, idx, one64);
        self.b.def_var(idx_var, next_idx);
        self.b.jump(hdr, &[]);

        self.b.switch_to_block(ok_bb);
        if self.needs_drop(arg_ty)? {
            self.drop_glue(src_addr, arg_ty, None)?;
        }
        let ov_in = self.canonical_owned(out_slot, os_ty)?;
        let ov = self.construct(ret_ty, ok_v, &[ov_in])?;
        if let Some(d) = dest {
            self.store(d, ov, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(err_bb);
        self.drop_glue(out_slot, os_ty, None)?;
        if self.needs_drop(arg_ty)? {
            self.drop_glue(src_addr, arg_ty, None)?;
        }
        let err_lay = self.lay(err_ty)?;
        let ev_in = if err_lay.size == 0 {
            V::Zst
        } else {
            let eslot = self.slot(err_lay.size, err_lay.align.max(1))?;
            let z8 = self.b.iconst(Type::I8, 0);
            let esz = self.b.iconst(Type::I64, err_lay.size as u128);
            self.b.memset(eslot, z8, esz);
            self.canonical_owned(eslot, err_ty)?
        };
        let ev = self.construct(ret_ty, err_v, &[ev_in])?;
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

    fn emit_posix_fs_op1(&mut self, sym: &str, p: Value, l: Value, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let Some(res_def) = self.world.prelude_def("Result", true) else {
            return Ok(None);
        };
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.tys.a(ret_ty) != res_def || self.world.tys.args_of(ret_ty).len() != 2 {
            return Ok(None);
        }
        let err_ty = self.world.tys.arg(ret_ty, 1);
        let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
            return Ok(None);
        };
        let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
            return Ok(None);
        };
        let Some((alloc_fn, dealloc_fn)) = self.alloc_import("__rust_alloc").zip(self.alloc_import("__rust_dealloc")) else {
            return Ok(None);
        };
        let op_sig = Signature {
            params: vec![AbiParam::new(Type::Ptr)],
            returns: vec![AbiParam::new(Type::I32)],
            call_conv: CallConv::C,
            variadic: None,
        };
        let op_fn = self
            .ctx
            .get_or_declare_func(self.module, sym, op_sig, Linkage::Import, Visibility::Default);
        let zero8 = self.b.iconst(Type::I8, 0);
        let zero32 = self.b.iconst(Type::I32, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let buf_sz = self.b.binary(BinaryOp::Iadd, l, one64);
        let buf = self.b.call(alloc_fn, &[buf_sz, one64], &[Type::Ptr])[0];
        let zero64 = self.b.iconst(Type::I64, 0);
        let has_b = self.b.icmp(IntCC::Ne, l, zero64);
        let cp_bb = self.b.create_block();
        let run_bb = self.b.create_block();
        self.b.brif(has_b, cp_bb, &[], run_bb, &[]);
        self.b.switch_to_block(cp_bb);
        self.b.memcpy(buf, p, l);
        self.b.jump(run_bb, &[]);
        self.b.switch_to_block(run_bb);
        let lp = self.b.cast(CastOp::Bitcast, Type::Ptr, l);
        let nul_at = self.b.binary(BinaryOp::Iadd, buf, lp);
        self.b.store(MemFlags::aligned(1), zero8, nul_at, 0);
        let rc = self.b.call(op_fn, &[buf], &[Type::I32])[0];
        self.b.call(dealloc_fn, &[buf, buf_sz, one64], &[]);

        let dest = self.dest(ret_ty)?;
        let ok = self.b.icmp(IntCC::Eq, rc, zero32);
        let ok_bb = self.b.create_block();
        let err_bb = self.b.create_block();
        let join = self.b.create_block();
        self.b.brif(ok, ok_bb, &[], err_bb, &[]);

        self.b.switch_to_block(ok_bb);
        let ov = self.construct(ret_ty, ok_v, &[V::Zst])?;
        if let Some(d) = dest {
            self.store(d, ov, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(err_bb);
        let Some(err_val) = self.emit_last_os_error(err_ty, expr)? else {
            return Ok(None);
        };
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

    #[allow(clippy::too_many_arguments)]
    fn emit_posix_fs_op2(&mut self, sym: &str, ap: Value, al: Value, bp: Value, bl: Value, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let Some(res_def) = self.world.prelude_def("Result", true) else {
            return Ok(None);
        };
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.tys.a(ret_ty) != res_def || self.world.tys.args_of(ret_ty).len() != 2 {
            return Ok(None);
        }
        let err_ty = self.world.tys.arg(ret_ty, 1);
        let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
            return Ok(None);
        };
        let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
            return Ok(None);
        };
        let Some((alloc_fn, dealloc_fn)) = self.alloc_import("__rust_alloc").zip(self.alloc_import("__rust_dealloc")) else {
            return Ok(None);
        };
        let op_sig = Signature {
            params: vec![AbiParam::new(Type::Ptr), AbiParam::new(Type::Ptr)],
            returns: vec![AbiParam::new(Type::I32)],
            call_conv: CallConv::C,
            variadic: None,
        };
        let op_fn = self
            .ctx
            .get_or_declare_func(self.module, sym, op_sig, Linkage::Import, Visibility::Default);
        let zero8 = self.b.iconst(Type::I8, 0);
        let zero32 = self.b.iconst(Type::I32, 0);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);

        let asz = self.b.binary(BinaryOp::Iadd, al, one64);
        let abuf = self.b.call(alloc_fn, &[asz, one64], &[Type::Ptr])[0];
        let has_a = self.b.icmp(IntCC::Ne, al, zero64);
        let cpa = self.b.create_block();
        let after_a = self.b.create_block();
        self.b.brif(has_a, cpa, &[], after_a, &[]);
        self.b.switch_to_block(cpa);
        self.b.memcpy(abuf, ap, al);
        self.b.jump(after_a, &[]);
        self.b.switch_to_block(after_a);
        let alp = self.b.cast(CastOp::Bitcast, Type::Ptr, al);
        let an = self.b.binary(BinaryOp::Iadd, abuf, alp);
        self.b.store(MemFlags::aligned(1), zero8, an, 0);

        let bsz = self.b.binary(BinaryOp::Iadd, bl, one64);
        let bbuf = self.b.call(alloc_fn, &[bsz, one64], &[Type::Ptr])[0];
        let has_b = self.b.icmp(IntCC::Ne, bl, zero64);
        let cpb = self.b.create_block();
        let after_b = self.b.create_block();
        self.b.brif(has_b, cpb, &[], after_b, &[]);
        self.b.switch_to_block(cpb);
        self.b.memcpy(bbuf, bp, bl);
        self.b.jump(after_b, &[]);
        self.b.switch_to_block(after_b);
        let blp = self.b.cast(CastOp::Bitcast, Type::Ptr, bl);
        let bn = self.b.binary(BinaryOp::Iadd, bbuf, blp);
        self.b.store(MemFlags::aligned(1), zero8, bn, 0);

        let rc = self.b.call(op_fn, &[abuf, bbuf], &[Type::I32])[0];
        self.b.call(dealloc_fn, &[bbuf, bsz, one64], &[]);
        self.b.call(dealloc_fn, &[abuf, asz, one64], &[]);

        let dest = self.dest(ret_ty)?;
        let ok = self.b.icmp(IntCC::Eq, rc, zero32);
        let ok_bb = self.b.create_block();
        let err_bb = self.b.create_block();
        let join = self.b.create_block();
        self.b.brif(ok, ok_bb, &[], err_bb, &[]);

        self.b.switch_to_block(ok_bb);
        let ov = self.construct(ret_ty, ok_v, &[V::Zst])?;
        if let Some(d) = dest {
            self.store(d, ov, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(err_bb);
        let Some(err_val) = self.emit_last_os_error(err_ty, expr)? else {
            return Ok(None);
        };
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

    fn emit_posix_fs_chmod(&mut self, p: Value, l: Value, perm_val: V, perm_ty: Ty, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let Some(res_def) = self.world.prelude_def("Result", true) else {
            return Ok(None);
        };
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.tys.a(ret_ty) != res_def || self.world.tys.args_of(ret_ty).len() != 2 {
            return Ok(None);
        }
        let err_ty = self.world.tys.arg(ret_ty, 1);
        let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
            return Ok(None);
        };
        let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
            return Ok(None);
        };
        let Some((alloc_fn, dealloc_fn)) = self.alloc_import("__rust_alloc").zip(self.alloc_import("__rust_dealloc")) else {
            return Ok(None);
        };
        if self.lay(perm_ty)?.size != 4 {
            return Ok(None);
        }
        let pp = self.spill(perm_val, perm_ty)?;
        let pa = self.place_addr(pp, perm_ty, expr)?;
        let mode = self.b.load(Type::I32, MemFlags::aligned(4), pa, 0);
        let chmod_sig = Signature::new(&[Type::Ptr, Type::I32], &[Type::I32]);
        let chmod_fn = self
            .ctx
            .get_or_declare_func(self.module, "chmod", chmod_sig, Linkage::Import, Visibility::Default);
        let zero8 = self.b.iconst(Type::I8, 0);
        let zero32 = self.b.iconst(Type::I32, 0);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let sz = self.b.binary(BinaryOp::Iadd, l, one64);
        let buf = self.b.call(alloc_fn, &[sz, one64], &[Type::Ptr])[0];
        let has_bytes = self.b.icmp(IntCC::Ne, l, zero64);
        let cp_bb = self.b.create_block();
        let after_cp = self.b.create_block();
        self.b.brif(has_bytes, cp_bb, &[], after_cp, &[]);
        self.b.switch_to_block(cp_bb);
        self.b.memcpy(buf, p, l);
        self.b.jump(after_cp, &[]);
        self.b.switch_to_block(after_cp);
        let lp = self.b.cast(CastOp::Bitcast, Type::Ptr, l);
        let nul = self.b.binary(BinaryOp::Iadd, buf, lp);
        self.b.store(MemFlags::aligned(1), zero8, nul, 0);
        let rc = self.b.call(chmod_fn, &[buf, mode], &[Type::I32])[0];
        self.b.call(dealloc_fn, &[buf, sz, one64], &[]);
        let dest = self.dest(ret_ty)?;
        let ok = self.b.icmp(IntCC::Eq, rc, zero32);
        let ok_bb = self.b.create_block();
        let err_bb = self.b.create_block();
        let join = self.b.create_block();
        self.b.brif(ok, ok_bb, &[], err_bb, &[]);
        self.b.switch_to_block(ok_bb);
        let ov = self.construct(ret_ty, ok_v, &[V::Zst])?;
        if let Some(d) = dest {
            self.store(d, ov, ret_ty)?;
        }
        self.b.jump(join, &[]);
        self.b.switch_to_block(err_bb);
        let Some(err_val) = self.emit_last_os_error(err_ty, expr)? else {
            return Ok(None);
        };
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

    fn emit_posix_fs_copy(&mut self, ap: Value, al: Value, bp: Value, bl: Value, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let Some(res_def) = self.world.prelude_def("Result", true) else {
            return Ok(None);
        };
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.tys.a(ret_ty) != res_def || self.world.tys.args_of(ret_ty).len() != 2 {
            return Ok(None);
        }
        if self.world.tys.kind(self.world.tys.arg(ret_ty, 0)) != K::U64 {
            return Ok(None);
        }
        let err_ty = self.world.tys.arg(ret_ty, 1);
        let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
            return Ok(None);
        };
        let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
            return Ok(None);
        };
        let Some((alloc_fn, dealloc_fn)) = self.alloc_import("__rust_alloc").zip(self.alloc_import("__rust_dealloc")) else {
            return Ok(None);
        };
        let helper_sig = Signature::new(&[Type::Ptr, Type::Ptr], &[Type::I64]);
        let helper_id = self.ctx.get_or_declare_func(
            self.module,
            "__front_posix_fs_copy",
            helper_sig.clone(),
            Linkage::Local,
            Visibility::Default,
        );
        if self.module.func(helper_id).body.is_none() {
            let open_fn = self.ctx.get_or_declare_func(
                self.module,
                "open",
                Signature::new(&[Type::Ptr, Type::I32, Type::I32], &[Type::I32]),
                Linkage::Import,
                Visibility::Default,
            );
            let read_fn = self.ctx.get_or_declare_func(
                self.module,
                "read",
                Signature::new(&[Type::I32, Type::Ptr, Type::I64], &[Type::I64]),
                Linkage::Import,
                Visibility::Default,
            );
            let write_fn = self.ctx.get_or_declare_func(
                self.module,
                "write",
                Signature::new(&[Type::I32, Type::Ptr, Type::I64], &[Type::I64]),
                Linkage::Import,
                Visibility::Default,
            );
            let close_fn = self.ctx.get_or_declare_func(
                self.module,
                "close",
                Signature::new(&[Type::I32], &[Type::I32]),
                Linkage::Import,
                Visibility::Default,
            );
            let fstat_fn = self.ctx.get_or_declare_func(
                self.module,
                "fstat",
                Signature::new(&[Type::I32, Type::Ptr], &[Type::I32]),
                Linkage::Import,
                Visibility::Default,
            );
            let fchmod_fn = self.ctx.get_or_declare_func(
                self.module,
                "fchmod",
                Signature::new(&[Type::I32, Type::I32], &[Type::I32]),
                Linkage::Import,
                Visibility::Default,
            );
            let saved_b = std::mem::replace(&mut self.b, FunctionBuilder::new(&helper_sig));
            let entry = self.b.entry_block();
            let ps = self.b.block_params(entry).to_vec();
            let src_p = ps[0];
            let dst_p = ps[1];
            let zero32 = self.b.iconst(Type::I32, 0);
            let flags_wct = self.b.iconst(Type::I32, 577);
            let mode_666 = self.b.iconst(Type::I32, 0o666);
            let mode_mask = self.b.iconst(Type::I32, 0o7777);
            let zero64 = self.b.iconst(Type::I64, 0);
            let neg1 = self.b.iconst(Type::I64, (-1i64) as u64 as u128);
            let buf_sz = self.b.iconst(Type::I64, 65536);
            let align8 = self.b.iconst(Type::I64, 8);
            let src_fd = self.b.call(open_fn, &[src_p, zero32, zero32], &[Type::I32])[0];
            let src_ok = self.b.icmp(IntCC::Sge, src_fd, zero32);
            let fail_early = self.b.create_block();
            let open_dst_bb = self.b.create_block();
            let fail_src = self.b.create_block();
            let copy_init = self.b.create_block();
            let rd_bb = self.b.create_block();
            let wr_init = self.b.create_block();
            let wr_bb = self.b.create_block();
            let wr_step = self.b.create_block();
            let fail_both = self.b.create_block();
            let ok_close = self.b.create_block();
            self.b.brif(src_ok, open_dst_bb, &[], fail_early, &[]);
            self.b.switch_to_block(fail_early);
            self.b.ret(&[neg1]);
            self.b.switch_to_block(open_dst_bb);
            let dst_fd = self.b.call(open_fn, &[dst_p, flags_wct, mode_666], &[Type::I32])[0];
            let dst_ok = self.b.icmp(IntCC::Sge, dst_fd, zero32);
            self.b.brif(dst_ok, copy_init, &[], fail_src, &[]);
            self.b.switch_to_block(fail_src);
            self.b.call(close_fn, &[src_fd], &[Type::I32]);
            self.b.ret(&[neg1]);
            self.b.switch_to_block(copy_init);
            let stat_ptr = self.slot(144, 8)?;
            let st_rc = self.b.call(fstat_fn, &[src_fd, stat_ptr], &[Type::I32])[0];
            let st_ok = self.b.icmp(IntCC::Eq, st_rc, zero32);
            let chmod_bb = self.b.create_block();
            let alloc_buf_bb = self.b.create_block();
            self.b.brif(st_ok, chmod_bb, &[], alloc_buf_bb, &[]);
            self.b.switch_to_block(chmod_bb);
            let st_mode_off = if cfg!(target_arch = "aarch64") { 16 } else { 24 };
            let st_mode = self.b.load(Type::I32, MemFlags::aligned(4), stat_ptr, st_mode_off);
            let perm_bits = self.b.binary(BinaryOp::Band, st_mode, mode_mask);
            self.b.call(fchmod_fn, &[dst_fd, perm_bits], &[Type::I32]);
            self.b.jump(alloc_buf_bb, &[]);
            self.b.switch_to_block(alloc_buf_bb);
            let buf = self.b.call(alloc_fn, &[buf_sz, align8], &[Type::Ptr])[0];
            let total_var = self.b.declare_var(Type::I64);
            let n_var = self.b.declare_var(Type::I64);
            let off_var = self.b.declare_var(Type::I64);
            self.b.def_var(total_var, zero64);
            self.b.jump(rd_bb, &[]);
            self.b.switch_to_block(rd_bb);
            let nr = self.b.call(read_fn, &[src_fd, buf, buf_sz], &[Type::I64])[0];
            let nr_err = self.b.icmp(IntCC::Slt, nr, zero64);
            let nr_check_eof = self.b.create_block();
            self.b.brif(nr_err, fail_both, &[], nr_check_eof, &[]);
            self.b.switch_to_block(nr_check_eof);
            let nr_eof = self.b.icmp(IntCC::Eq, nr, zero64);
            self.b.brif(nr_eof, ok_close, &[], wr_init, &[]);
            self.b.switch_to_block(wr_init);
            self.b.def_var(n_var, nr);
            self.b.def_var(off_var, zero64);
            self.b.jump(wr_bb, &[]);
            self.b.switch_to_block(wr_bb);
            let cur_off = self.b.use_var(off_var);
            let cur_n = self.b.use_var(n_var);
            let rem = self.b.binary(BinaryOp::Isub, cur_n, cur_off);
            let done_wr = self.b.icmp(IntCC::Eq, rem, zero64);
            self.b.brif(done_wr, rd_bb, &[], wr_step, &[]);
            self.b.switch_to_block(wr_step);
            let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, cur_off);
            let wptr = self.b.binary(BinaryOp::Iadd, buf, off_p);
            let nw = self.b.call(write_fn, &[dst_fd, wptr, rem], &[Type::I64])[0];
            let nw_err = self.b.icmp(IntCC::Sle, nw, zero64);
            let wr_adv = self.b.create_block();
            self.b.brif(nw_err, fail_both, &[], wr_adv, &[]);
            self.b.switch_to_block(wr_adv);
            let next_off = self.b.binary(BinaryOp::Iadd, cur_off, nw);
            let prev_tot = self.b.use_var(total_var);
            let next_tot = self.b.binary(BinaryOp::Iadd, prev_tot, nw);
            self.b.def_var(off_var, next_off);
            self.b.def_var(total_var, next_tot);
            self.b.jump(wr_bb, &[]);
            self.b.switch_to_block(fail_both);
            self.b.call(dealloc_fn, &[buf, buf_sz, align8], &[]);
            self.b.call(close_fn, &[dst_fd], &[Type::I32]);
            self.b.call(close_fn, &[src_fd], &[Type::I32]);
            self.b.ret(&[neg1]);
            self.b.switch_to_block(ok_close);
            self.b.call(dealloc_fn, &[buf, buf_sz, align8], &[]);
            self.b.call(close_fn, &[dst_fd], &[Type::I32]);
            self.b.call(close_fn, &[src_fd], &[Type::I32]);
            let tot = self.b.use_var(total_var);
            self.b.ret(&[tot]);
            let finished = std::mem::replace(&mut self.b, saved_b);
            self.module.funcs[helper_id].body = Some(finished.finish());
        }
        let zero8 = self.b.iconst(Type::I8, 0);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let asz = self.b.binary(BinaryOp::Iadd, al, one64);
        let abuf = self.b.call(alloc_fn, &[asz, one64], &[Type::Ptr])[0];
        let has_a = self.b.icmp(IntCC::Ne, al, zero64);
        let cpa = self.b.create_block();
        let after_a = self.b.create_block();
        self.b.brif(has_a, cpa, &[], after_a, &[]);
        self.b.switch_to_block(cpa);
        self.b.memcpy(abuf, ap, al);
        self.b.jump(after_a, &[]);
        self.b.switch_to_block(after_a);
        let alp = self.b.cast(CastOp::Bitcast, Type::Ptr, al);
        let an = self.b.binary(BinaryOp::Iadd, abuf, alp);
        self.b.store(MemFlags::aligned(1), zero8, an, 0);

        let bsz = self.b.binary(BinaryOp::Iadd, bl, one64);
        let bbuf = self.b.call(alloc_fn, &[bsz, one64], &[Type::Ptr])[0];
        let has_b = self.b.icmp(IntCC::Ne, bl, zero64);
        let cpb = self.b.create_block();
        let after_b = self.b.create_block();
        self.b.brif(has_b, cpb, &[], after_b, &[]);
        self.b.switch_to_block(cpb);
        self.b.memcpy(bbuf, bp, bl);
        self.b.jump(after_b, &[]);
        self.b.switch_to_block(after_b);
        let blp = self.b.cast(CastOp::Bitcast, Type::Ptr, bl);
        let bn = self.b.binary(BinaryOp::Iadd, bbuf, blp);
        self.b.store(MemFlags::aligned(1), zero8, bn, 0);

        let copied = self.b.call(helper_id, &[abuf, bbuf], &[Type::I64])[0];
        self.b.call(dealloc_fn, &[bbuf, bsz, one64], &[]);
        self.b.call(dealloc_fn, &[abuf, asz, one64], &[]);

        let dest = self.dest(ret_ty)?;
        let ok = self.b.icmp(IntCC::Sge, copied, zero64);
        let ok_bb = self.b.create_block();
        let err_bb = self.b.create_block();
        let join = self.b.create_block();
        self.b.brif(ok, ok_bb, &[], err_bb, &[]);
        self.b.switch_to_block(ok_bb);
        let ov = self.construct(ret_ty, ok_v, &[V::Scalar(copied)])?;
        if let Some(d) = dest {
            self.store(d, ov, ret_ty)?;
        }
        self.b.jump(join, &[]);
        self.b.switch_to_block(err_bb);
        let Some(err_val) = self.emit_last_os_error(err_ty, expr)? else {
            return Ok(None);
        };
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

    fn emit_posix_fs_remove_dir_all(&mut self, p: Value, l: Value, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let Some(res_def) = self.world.prelude_def("Result", true) else {
            return Ok(None);
        };
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.tys.a(ret_ty) != res_def || self.world.tys.args_of(ret_ty).len() != 2 {
            return Ok(None);
        }
        let err_ty = self.world.tys.arg(ret_ty, 1);
        let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
            return Ok(None);
        };
        let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
            return Ok(None);
        };
        let Some((alloc_fn, dealloc_fn)) = self.alloc_import("__rust_alloc").zip(self.alloc_import("__rust_dealloc")) else {
            return Ok(None);
        };
        let helper_sig = Signature::new(&[Type::Ptr], &[Type::I32]);
        let helper_id = self.ctx.get_or_declare_func(
            self.module,
            "__front_posix_remove_dir_all",
            helper_sig.clone(),
            Linkage::Local,
            Visibility::Default,
        );
        if self.module.func(helper_id).body.is_none() {
            let unlink_fn = self.ctx.get_or_declare_func(
                self.module,
                "unlink",
                Signature::new(&[Type::Ptr], &[Type::I32]),
                Linkage::Import,
                Visibility::Default,
            );
            let rmdir_fn = self.ctx.get_or_declare_func(
                self.module,
                "rmdir",
                Signature::new(&[Type::Ptr], &[Type::I32]),
                Linkage::Import,
                Visibility::Default,
            );
            let opendir_fn = self.ctx.get_or_declare_func(
                self.module,
                "opendir",
                Signature::new(&[Type::Ptr], &[Type::Ptr]),
                Linkage::Import,
                Visibility::Default,
            );
            let readdir_fn = self.ctx.get_or_declare_func(
                self.module,
                "readdir",
                Signature::new(&[Type::Ptr], &[Type::Ptr]),
                Linkage::Import,
                Visibility::Default,
            );
            let closedir_fn = self.ctx.get_or_declare_func(
                self.module,
                "closedir",
                Signature::new(&[Type::Ptr], &[Type::I32]),
                Linkage::Import,
                Visibility::Default,
            );
            let strlen_fn = self.ctx.get_or_declare_func(
                self.module,
                "strlen",
                Signature::new(&[Type::Ptr], &[Type::I64]),
                Linkage::Import,
                Visibility::Default,
            );
            let saved_b = std::mem::replace(&mut self.b, FunctionBuilder::new(&helper_sig));
            let entry = self.b.entry_block();
            let path_p = self.b.block_params(entry)[0];
            let zero8 = self.b.iconst(Type::I8, 0);
            let dot8 = self.b.iconst(Type::I8, b'.' as u128);
            let slash8 = self.b.iconst(Type::I8, b'/' as u128);
            let zero32 = self.b.iconst(Type::I32, 0);
            let neg1_32 = self.b.iconst(Type::I32, (-1i32) as u32 as u128);
            let null_p = self.b.iconst(Type::Ptr, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let two64 = self.b.iconst(Type::I64, 2);
            let dname_off = self.b.iconst(Type::Ptr, 19);

            let urc = self.b.call(unlink_fn, &[path_p], &[Type::I32])[0];
            let unlinked = self.b.icmp(IntCC::Eq, urc, zero32);
            let ret_ok = self.b.create_block();
            let try_dir = self.b.create_block();
            let ret_err = self.b.create_block();
            let loop_hdr = self.b.create_block();
            let check_dot = self.b.create_block();
            let check_dot2 = self.b.create_block();
            let check_dotdot = self.b.create_block();
            let rec_child = self.b.create_block();
            let fail_close = self.b.create_block();
            let done_dir = self.b.create_block();

            self.b.brif(unlinked, ret_ok, &[], try_dir, &[]);
            self.b.switch_to_block(ret_ok);
            self.b.ret(&[zero32]);

            self.b.switch_to_block(try_dir);
            let dir = self.b.call(opendir_fn, &[path_p], &[Type::Ptr])[0];
            let dir_null = self.b.icmp(IntCC::Eq, dir, null_p);
            self.b.brif(dir_null, ret_err, &[], loop_hdr, &[]);
            self.b.switch_to_block(ret_err);
            self.b.ret(&[neg1_32]);

            self.b.switch_to_block(loop_hdr);
            let ent = self.b.call(readdir_fn, &[dir], &[Type::Ptr])[0];
            let ent_null = self.b.icmp(IntCC::Eq, ent, null_p);
            self.b.brif(ent_null, done_dir, &[], check_dot, &[]);

            self.b.switch_to_block(check_dot);
            let dname = self.b.binary(BinaryOp::Iadd, ent, dname_off);
            let b0 = self.b.load(Type::I8, MemFlags::aligned(1), dname, 0);
            let is_d0 = self.b.icmp(IntCC::Eq, b0, dot8);
            self.b.brif(is_d0, check_dot2, &[], rec_child, &[]);

            self.b.switch_to_block(check_dot2);
            let b1 = self.b.load(Type::I8, MemFlags::aligned(1), dname, 1);
            let is_end1 = self.b.icmp(IntCC::Eq, b1, zero8);
            let check_b1_dot = self.b.create_block();
            self.b.brif(is_end1, loop_hdr, &[], check_b1_dot, &[]);
            self.b.switch_to_block(check_b1_dot);
            let is_d1 = self.b.icmp(IntCC::Eq, b1, dot8);
            self.b.brif(is_d1, check_dotdot, &[], rec_child, &[]);

            self.b.switch_to_block(check_dotdot);
            let b2 = self.b.load(Type::I8, MemFlags::aligned(1), dname, 2);
            let is_end2 = self.b.icmp(IntCC::Eq, b2, zero8);
            self.b.brif(is_end2, loop_hdr, &[], rec_child, &[]);

            self.b.switch_to_block(rec_child);
            let plen = self.b.call(strlen_fn, &[path_p], &[Type::I64])[0];
            let nlen = self.b.call(strlen_fn, &[dname], &[Type::I64])[0];
            let pn = self.b.binary(BinaryOp::Iadd, plen, nlen);
            let total_sz = self.b.binary(BinaryOp::Iadd, pn, two64);
            let child = self.b.call(alloc_fn, &[total_sz, one64], &[Type::Ptr])[0];
            self.b.memcpy(child, path_p, plen);
            let plen_p = self.b.cast(CastOp::Bitcast, Type::Ptr, plen);
            let slash_pos = self.b.binary(BinaryOp::Iadd, child, plen_p);
            self.b.store(MemFlags::aligned(1), slash8, slash_pos, 0);
            let one_p = self.b.iconst(Type::Ptr, 1);
            let name_dst = self.b.binary(BinaryOp::Iadd, slash_pos, one_p);
            self.b.memcpy(name_dst, dname, nlen);
            let nlen_p = self.b.cast(CastOp::Bitcast, Type::Ptr, nlen);
            let nul_pos = self.b.binary(BinaryOp::Iadd, name_dst, nlen_p);
            self.b.store(MemFlags::aligned(1), zero8, nul_pos, 0);
            let crc = self.b.call(helper_id, &[child], &[Type::I32])[0];
            self.b.call(dealloc_fn, &[child, total_sz, one64], &[]);
            let cok = self.b.icmp(IntCC::Eq, crc, zero32);
            self.b.brif(cok, loop_hdr, &[], fail_close, &[]);

            self.b.switch_to_block(fail_close);
            self.b.call(closedir_fn, &[dir], &[Type::I32]);
            self.b.ret(&[neg1_32]);

            self.b.switch_to_block(done_dir);
            self.b.call(closedir_fn, &[dir], &[Type::I32]);
            let rrc = self.b.call(rmdir_fn, &[path_p], &[Type::I32])[0];
            self.b.ret(&[rrc]);

            let finished = std::mem::replace(&mut self.b, saved_b);
            self.module.funcs[helper_id].body = Some(finished.finish());
        }
        let zero8 = self.b.iconst(Type::I8, 0);
        let zero32 = self.b.iconst(Type::I32, 0);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let sz = self.b.binary(BinaryOp::Iadd, l, one64);
        let buf = self.b.call(alloc_fn, &[sz, one64], &[Type::Ptr])[0];
        let has_bytes = self.b.icmp(IntCC::Ne, l, zero64);
        let cp_bb = self.b.create_block();
        let after_cp = self.b.create_block();
        self.b.brif(has_bytes, cp_bb, &[], after_cp, &[]);
        self.b.switch_to_block(cp_bb);
        self.b.memcpy(buf, p, l);
        self.b.jump(after_cp, &[]);
        self.b.switch_to_block(after_cp);
        let lp = self.b.cast(CastOp::Bitcast, Type::Ptr, l);
        let nul = self.b.binary(BinaryOp::Iadd, buf, lp);
        self.b.store(MemFlags::aligned(1), zero8, nul, 0);
        let rc = self.b.call(helper_id, &[buf], &[Type::I32])[0];
        self.b.call(dealloc_fn, &[buf, sz, one64], &[]);
        let dest = self.dest(ret_ty)?;
        let ok = self.b.icmp(IntCC::Eq, rc, zero32);
        let ok_bb = self.b.create_block();
        let err_bb = self.b.create_block();
        let join = self.b.create_block();
        self.b.brif(ok, ok_bb, &[], err_bb, &[]);
        self.b.switch_to_block(ok_bb);
        let ov = self.construct(ret_ty, ok_v, &[V::Zst])?;
        if let Some(d) = dest {
            self.store(d, ov, ret_ty)?;
        }
        self.b.jump(join, &[]);
        self.b.switch_to_block(err_bb);
        let Some(err_val) = self.emit_last_os_error(err_ty, expr)? else {
            return Ok(None);
        };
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

    fn try_lower_env_var(&mut self, arg: (V, Ty), ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let Some(res_def) = self.world.prelude_def("Result", true) else {
            return Ok(None);
        };
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.tys.a(ret_ty) != res_def || self.world.tys.args_of(ret_ty).len() != 2 {
            return Ok(None);
        }
        let str_ty = self.world.tys.arg(ret_ty, 0);
        let ve_ty = self.world.tys.arg(ret_ty, 1);
        if self.world.tys.kind(str_ty) != K::Adt
            || self.world.path_small(self.world.tys.a(str_ty)) != "alloc::string::String"
            || self.world.tys.kind(ve_ty) != K::Adt
            || self.world.path_small(self.world.tys.a(ve_ty)) != "std::env::VarError"
        {
            return Ok(None);
        }
        let ve_def = self.world.tys.a(ve_ty);
        let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
            return Ok(None);
        };
        let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
            return Ok(None);
        };
        let Some(np_v) = self.adt_variant_by_name(ve_def, "NotPresent") else {
            return Ok(None);
        };
        let Some((kptr, klen, drop_k)) = self.extract_as_bytes_arg(arg, expr)? else {
            return Ok(None);
        };
        let Some((vec_off, vec_ty)) = self.field_offset_by_name(str_ty, "vec")? else {
            return Ok(None);
        };
        let Some((ptr_off, cap_off, len_off, _)) = self.vec_field_offsets(vec_ty)? else {
            return Ok(None);
        };
        let Some((alloc_fn, dealloc_fn)) = self.alloc_import("__rust_alloc").zip(self.alloc_import("__rust_dealloc")) else {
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
        let eq32 = self.b.iconst(Type::I32, b'=' as u128);
        let zero8 = self.b.iconst(Type::I8, 0);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let null_p = self.b.iconst(Type::Ptr, 0);

        let k_empty = self.b.icmp(IntCC::Eq, klen, zero64);
        let np_bb = self.b.create_block();
        let scan_bb = self.b.create_block();
        let lookup_bb = self.b.create_block();
        let found_bb = self.b.create_block();
        let join = self.b.create_block();
        self.b.brif(k_empty, np_bb, &[], scan_bb, &[]);

        self.b.switch_to_block(scan_bb);
        let nul_hit = self.b.call(memchr_fn, &[kptr, zero32, klen], &[Type::Ptr])[0];
        let eq_hit = self.b.call(memchr_fn, &[kptr, eq32, klen], &[Type::Ptr])[0];
        let has_nul = self.b.icmp(IntCC::Ne, nul_hit, null_p);
        let has_eq = self.b.icmp(IntCC::Ne, eq_hit, null_p);
        let bad_key = self.b.binary(BinaryOp::Bor, has_nul, has_eq);
        self.b.brif(bad_key, np_bb, &[], lookup_bb, &[]);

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
        self.b.brif(is_null, np_bb, &[], found_bb, &[]);

        self.b.switch_to_block(found_bb);
        let vlen = self.b.call(strlen_fn, &[val_c], &[Type::I64])[0];
        let has_v = self.b.icmp(IntCC::Ne, vlen, zero64);
        let alloc_v = self.b.create_block();
        let build_s = self.b.create_block();
        let vp_var = self.b.declare_var(Type::Ptr);
        let vc_var = self.b.declare_var(Type::I64);
        let dangling = self.b.iconst(Type::Ptr, 1);
        self.b.def_var(vp_var, dangling);
        self.b.def_var(vc_var, zero64);
        self.b.brif(has_v, alloc_v, &[], build_s, &[]);

        self.b.switch_to_block(alloc_v);
        let vb = self.b.call(alloc_fn, &[vlen, one64], &[Type::Ptr])[0];
        self.b.memcpy(vb, val_c, vlen);
        self.b.def_var(vp_var, vb);
        self.b.def_var(vc_var, vlen);
        self.b.jump(build_s, &[]);

        self.b.switch_to_block(build_s);
        let slay = self.lay(str_ty)?;
        let sslot = self.slot(slay.size.max(1), slay.align.max(1))?;
        let vbase = self.ptr_add(sslot, vec_off);
        let vp = self.b.use_var(vp_var);
        let vc = self.b.use_var(vc_var);
        self.b.store(MemFlags::aligned(8), vp, vbase, ptr_off as i32);
        self.b.store(MemFlags::aligned(8), vc, vbase, cap_off as i32);
        self.b.store(MemFlags::aligned(8), vlen, vbase, len_off as i32);
        let sval = self.canonical_owned(sslot, str_ty)?;
        let ov = self.construct(ret_ty, ok_v, &[sval])?;
        if let Some(d) = dest {
            self.store(d, ov, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(np_bb);
        let np_val = self.construct(ve_ty, np_v, &[])?;
        let ev = self.construct(ret_ty, err_v, &[np_val])?;
        if let Some(d) = dest {
            self.store(d, ev, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(join);
        self.drop_temp_arg(drop_k)?;
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    fn try_lower_command_method(
        &mut self,
        name: &str,
        values: &[(V, Ty)],
        recv_ty: Ty,
        inner_ty: Ty,
        ret_ty: Ty,
        expr: u32,
    ) -> R<Option<V>> {
        let Some((in_off, sys_cmd_ty)) = self.field_offset_by_name(inner_ty, "inner")? else {
            return Ok(None);
        };
        let Some(os_adt) = self.world.path_def("std::ffi::os_str::OsStr") else {
            return Ok(None);
        };
        let os_adt_ty = self.world.tys.adt(os_adt, &[]);
        let os_ref = self.world.tys.reference(os_adt_ty, false);
        let sys_cmd_mut = self.world.tys.reference(sys_cmd_ty, true);
        let cmd_ptr = self.scalar(values[0].0, recv_ty)?;
        let sys_ptr = self.ptr_add(cmd_ptr, in_off);
        if name == "arg"
            && values.len() == 2
            && let Some((p, l, drop_p)) = self.extract_as_bytes_arg(values[1], expr)?
            && let Some((mdef, _)) = self.world.ext_methods(sys_cmd_ty, "arg", true).first().copied()
            && self
                .call_std_non_generic_fn(mdef, &[(V::Scalar(sys_ptr), sys_cmd_mut), (V::Pair(p, l), os_ref)], Tys::UNIT, expr)?
                .is_some()
        {
            self.drop_temp_arg(drop_p)?;
            return Ok(Some(values[0].0));
        }
        if name == "arg0"
            && values.len() == 2
            && let Some((p, l, drop_p)) = self.extract_as_bytes_arg(values[1], expr)?
            && let Some((mdef, _)) = self.world.ext_methods(sys_cmd_ty, "set_arg_0", true).first().copied()
            && self
                .call_std_non_generic_fn(mdef, &[(V::Scalar(sys_ptr), sys_cmd_mut), (V::Pair(p, l), os_ref)], Tys::UNIT, expr)?
                .is_some()
        {
            self.drop_temp_arg(drop_p)?;
            return Ok(Some(values[0].0));
        }
        if name == "pre_exec"
            && values.len() == 2
            && let Some((mdef, _)) = self.world.ext_methods(sys_cmd_ty, "pre_exec", true).first().copied()
        {
            let msig = self.world.ext_def_ty(mdef);
            if !msig.is_none() && self.world.tys.kind(msig) == K::FnPtr && self.world.tys.args_of(msig).len() >= 3 {
                let box_dyn_ty = self.world.normalize_deep(self.world.tys.arg(msig, 1));
                if self.world.tys.kind(box_dyn_ty) == K::Adt
                    && !self.world.tys.args_of(box_dyn_ty).is_empty()
                    && self.world.tys.kind(self.world.tys.arg(box_dyn_ty, 0)) == K::Dyn
                {
                    let dyn_ty = self.world.tys.arg(box_dyn_ty, 0);
                    let dyn_id = self.world.tys.a(dyn_ty);
                    let f_ty = values[1].1;
                    let f_lay = self.lay(f_ty)?;
                    let data_ptr = if f_lay.size == 0 {
                        Some(self.b.iconst(Type::Ptr, f_lay.align.max(1) as u128))
                    } else if let Some(alloc_fn) = self.alloc_import("__rust_alloc") {
                        let sz = self.b.iconst(Type::I64, f_lay.size as u128);
                        let al = self.b.iconst(Type::I64, f_lay.align.max(1) as u128);
                        let p = self.b.call(alloc_fn, &[sz, al], &[Type::Ptr])[0];
                        self.store(Place::Mem(p, None), values[1].0, f_ty)?;
                        Some(p)
                    } else {
                        None
                    };
                    if let Some(dp) = data_ptr {
                        let vt_id = self.ensure_vtable(f_ty, dyn_id, expr)?;
                        let vt_ptr = self.b.data_addr(vt_id, 0);
                        if self
                            .call_std_non_generic_fn(
                                mdef,
                                &[(V::Scalar(sys_ptr), sys_cmd_mut), (V::Pair(dp, vt_ptr), box_dyn_ty)],
                                Tys::UNIT,
                                expr,
                            )?
                            .is_some()
                        {
                            return Ok(Some(values[0].0));
                        }
                    }
                }
            }
        }
        if matches!(name, "uid" | "gid")
            && values.len() == 2
            && values[1].1 == Tys::U32
            && let Some((f_off, opt_ty)) = self.field_offset_by_name(sys_cmd_ty, name)?
            && self.world.tys.kind(opt_ty) == K::Adt
            && self.world.prelude_def("Option", true) == Some(self.world.tys.a(opt_ty))
            && let Some(some_v) = self.adt_variant_by_name(self.world.tys.a(opt_ty), "Some")
        {
            let sv = self.construct(opt_ty, some_v, &[values[1].0])?;
            let dst = self.ptr_add(sys_ptr, f_off);
            self.store(Place::Mem(dst, None), sv, opt_ty)?;
            return Ok(Some(values[0].0));
        }
        if name == "current_dir"
            && values.len() == 2
            && let Some((p, l, drop_p)) = self.extract_as_bytes_arg(values[1], expr)?
            && let Some((mdef, _)) = self.world.ext_methods(sys_cmd_ty, "cwd", true).first().copied()
            && self
                .call_std_non_generic_fn(mdef, &[(V::Scalar(sys_ptr), sys_cmd_mut), (V::Pair(p, l), os_ref)], Tys::UNIT, expr)?
                .is_some()
        {
            self.drop_temp_arg(drop_p)?;
            return Ok(Some(values[0].0));
        }
        if name == "env_remove"
            && values.len() == 2
            && let Some((env_off, env_ty)) = self.field_offset_by_name(sys_cmd_ty, "env")?
            && let Some((kp, kl, dk)) = self.extract_as_bytes_arg(values[1], expr)?
            && let Some((rem_def, _)) = self.world.ext_methods(env_ty, "remove", true).first().copied()
        {
            let env_ptr = self.ptr_add(sys_ptr, env_off);
            let env_mut = self.world.tys.reference(env_ty, true);
            if self
                .call_std_non_generic_fn(
                    rem_def,
                    &[(V::Scalar(env_ptr), env_mut), (V::Pair(kp, kl), os_ref)],
                    Tys::UNIT,
                    expr,
                )?
                .is_some()
            {
                self.drop_temp_arg(dk)?;
                return Ok(Some(values[0].0));
            }
        }
        if name == "env"
            && values.len() == 3
            && let Some((env_off, env_ty)) = self.field_offset_by_name(sys_cmd_ty, "env")?
            && let Some((kp, kl, dk)) = self.extract_as_bytes_arg(values[1], expr)?
            && let Some((vp, vl, dv)) = self.extract_as_bytes_arg(values[2], expr)?
            && let Some((set_def, _)) = self.world.ext_methods(env_ty, "set", true).first().copied()
        {
            let env_ptr = self.ptr_add(sys_ptr, env_off);
            let env_mut = self.world.tys.reference(env_ty, true);
            if self
                .call_std_non_generic_fn(
                    set_def,
                    &[(V::Scalar(env_ptr), env_mut), (V::Pair(kp, kl), os_ref), (V::Pair(vp, vl), os_ref)],
                    Tys::UNIT,
                    expr,
                )?
                .is_some()
            {
                self.drop_temp_arg(dv)?;
                self.drop_temp_arg(dk)?;
                return Ok(Some(values[0].0));
            }
        }
        if matches!(name, "stdin" | "stdout" | "stderr")
            && values.len() == 2
            && let Some((mdef, _)) = self.world.ext_methods(sys_cmd_ty, name, true).first().copied()
            && let Some((_, opt_stdio_ty)) = self.field_offset_by_name(sys_cmd_ty, "stdin")?
            && self.world.tys.kind(opt_stdio_ty) == K::Adt
            && !self.world.tys.args_of(opt_stdio_ty).is_empty()
        {
            let sys_stdio_ty = self.world.tys.arg(opt_stdio_ty, 0);
            let sys_stdio_def = self.world.tys.a(sys_stdio_ty);
            let arg_ty = values[1].1;
            let sys_stdio_val =
                if self.world.tys.kind(arg_ty) == K::Adt && self.world.path_small(self.world.tys.a(arg_ty)) == "std::process::Stdio" {
                    let sp = self.spill(values[1].0, arg_ty)?;
                    let sa = self.place_addr(sp, arg_ty, expr)?;
                    Some(self.read(Place::Mem(sa, None), sys_stdio_ty)?)
                } else if self.world.tys.kind(arg_ty) == K::Adt
                    && matches!(
                        self.world.path_small(self.world.tys.a(arg_ty)).as_str(),
                        "std::fs::File"
                            | "std::io::pipe::PipeWriter"
                            | "std::io::pipe::PipeReader"
                            | "std::os::fd::owned::OwnedFd"
                            | "std::process::ChildStdin"
                            | "std::process::ChildStdout"
                            | "std::process::ChildStderr"
                    )
                    && self.lay(arg_ty)?.size == 4
                    && let Some(fd_v) = self.adt_variant_by_name(sys_stdio_def, "Fd")
                {
                    let fp = self.spill(values[1].0, arg_ty)?;
                    let fa = self.place_addr(fp, arg_ty, expr)?;
                    let raw_fd = self.b.load(Type::I32, MemFlags::aligned(4), fa, 0);
                    Some(self.construct(sys_stdio_ty, fd_v, &[V::Scalar(raw_fd)])?)
                } else {
                    None
                };
            if let Some(sv) = sys_stdio_val
                && self
                    .call_std_non_generic_fn(mdef, &[(V::Scalar(sys_ptr), sys_cmd_mut), (sv, sys_stdio_ty)], Tys::UNIT, expr)?
                    .is_some()
            {
                return Ok(Some(values[0].0));
            }
        }
        if name == "args"
            && values.len() == 2
            && let Some((mdef, _)) = self.world.ext_methods(sys_cmd_ty, "arg", true).first().copied()
            && self.world.ext_mono(mdef, Tys::UNIT).is_some()
        {
            let (src_v, src_ty) = values[1];
            let slice_info = if self.world.tys.kind(src_ty).is_ref() {
                let si = self.world.tys.inner(src_ty);
                if self.world.tys.kind(si) == K::Slice {
                    let (p, l) = self.pair(src_v, src_ty)?;
                    Some((p, l, self.world.tys.inner(si), None))
                } else if self.world.tys.kind(si) == K::Array {
                    let p = self.scalar(src_v, src_ty)?;
                    let l = self.b.iconst(Type::I64, self.world.tys.b(si) as u128);
                    Some((p, l, self.world.tys.inner(si), None))
                } else if let Some((po, _, lo, et)) = self.vec_field_offsets(si)? {
                    let a = self.scalar(src_v, src_ty)?;
                    let p = self.b.load(Type::Ptr, MemFlags::aligned(8), a, po as i32);
                    let l = self.b.load(Type::I64, MemFlags::aligned(8), a, lo as i32);
                    Some((p, l, et, None))
                } else {
                    None
                }
            } else if self.world.tys.kind(src_ty) == K::Array {
                let sp = self.spill(src_v, src_ty)?;
                let p = self.place_addr(sp, src_ty, expr)?;
                let l = self.b.iconst(Type::I64, self.world.tys.b(src_ty) as u128);
                let drop_i = if self.needs_drop(src_ty)? { Some((p, src_ty)) } else { None };
                Some((p, l, self.world.tys.inner(src_ty), drop_i))
            } else if let Some((po, _, lo, et)) = self.vec_field_offsets(src_ty)? {
                let sp = self.spill(src_v, src_ty)?;
                let a = self.place_addr(sp, src_ty, expr)?;
                let p = self.b.load(Type::Ptr, MemFlags::aligned(8), a, po as i32);
                let l = self.b.load(Type::I64, MemFlags::aligned(8), a, lo as i32);
                let drop_i = if self.needs_drop(src_ty)? { Some((a, src_ty)) } else { None };
                Some((p, l, et, drop_i))
            } else {
                None
            };
            if let Some((base_ptr, len, elem_ty, drop_src)) = slice_info {
                let elem_lay = self.lay(elem_ty)?;
                let elem_ref_ty = self.world.tys.reference(elem_ty, false);
                let idx_var = self.b.declare_var(Type::I64);
                let zero = self.b.iconst(Type::I64, 0);
                let one = self.b.iconst(Type::I64, 1);
                self.b.def_var(idx_var, zero);
                let hdr = self.b.create_block();
                let body = self.b.create_block();
                let done = self.b.create_block();
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(hdr);
                let idx = self.b.use_var(idx_var);
                let more = self.b.icmp(IntCC::Ult, idx, len);
                self.b.brif(more, body, &[], done, &[]);
                self.b.switch_to_block(body);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let off = self.b.binary(BinaryOp::Imul, idx, es);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                let ep = self.b.binary(BinaryOp::Iadd, base_ptr, off_p);
                if let Some((ap, al, da)) = self.extract_as_bytes_arg((V::Scalar(ep), elem_ref_ty), expr)? {
                    let _ = self.call_std_non_generic_fn(
                        mdef,
                        &[(V::Scalar(sys_ptr), sys_cmd_mut), (V::Pair(ap, al), os_ref)],
                        Tys::UNIT,
                        expr,
                    )?;
                    self.drop_temp_arg(da)?;
                }
                let nxt = self.b.binary(BinaryOp::Iadd, idx, one);
                self.b.def_var(idx_var, nxt);
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(done);
                self.drop_temp_arg(drop_src)?;
                return Ok(Some(values[0].0));
            }
            if let Some(item_ty) = self.iter_item_ty(src_ty)?
                && let Some(opt_def) = self.world.prelude_def("Option", true)
                && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
            {
                let sp = self.spill(src_v, src_ty)?;
                let iter_addr = self.place_addr(sp, src_ty, expr)?;
                let opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
                let hdr = self.b.create_block();
                let body = self.b.create_block();
                let done = self.b.create_block();
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(hdr);
                if let Some(nv) = self.emit_iter_next(iter_addr, src_ty, opt_ty, expr)? {
                    if !self.dead() {
                        let np = self.spill(nv, opt_ty)?;
                        let is_some = self
                            .variant_test(np, opt_ty, some_v)?
                            .ok_or(crate::Error::Unsupported("Option::Some", expr))?;
                        self.b.brif(is_some, body, &[], done, &[]);
                        self.b.switch_to_block(body);
                        let pay_p = self.project_field_any(np, opt_ty, some_v, 0, expr)?;
                        let iv = self.read(pay_p, item_ty)?;
                        if let Some((ap, al, da)) = self.extract_as_bytes_arg((iv, item_ty), expr)? {
                            let _ = self.call_std_non_generic_fn(
                                mdef,
                                &[(V::Scalar(sys_ptr), sys_cmd_mut), (V::Pair(ap, al), os_ref)],
                                Tys::UNIT,
                                expr,
                            )?;
                            self.drop_temp_arg(da)?;
                        }
                        if !self.dead() {
                            self.b.jump(hdr, &[]);
                        }
                    }
                    self.b.switch_to_block(done);
                    if self.needs_drop(src_ty)? {
                        self.drop_glue(iter_addr, src_ty, None)?;
                    }
                    return Ok(Some(values[0].0));
                }
            }
        }
        if name == "envs"
            && values.len() == 2
            && self.world.tys.kind(recv_ty) == K::RefMut
            && ret_ty == recv_ty
            && let Some((env_off, env_ty)) = self.field_offset_by_name(sys_cmd_ty, "env")?
            && let Some((set_def, _)) = self.world.ext_methods(env_ty, "set", true).first().copied()
            && self.world.ext_mono(set_def, Tys::UNIT).is_some()
            && let Some(opt_def) = self.world.prelude_def("Option", true)
            && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
        {
            let env_ptr = self.ptr_add(sys_ptr, env_off);
            let env_mut = self.world.tys.reference(env_ty, true);
            let (src_v, src_ty) = values[1];
            if self.world.tys.kind(src_ty) == K::Array
                || (self.world.tys.kind(src_ty) == K::Adt && self.world.prelude_def("Vec", true) == Some(self.world.tys.a(src_ty)))
            {
                let sp = self.spill(src_v, src_ty)?;
                let va = self.place_addr(sp, src_ty, expr)?;
                let src_ref = self.world.tys.reference(src_ty, false);
                let Some((base, len, et)) = self.extract_slice_pair(V::Scalar(va), src_ref, src_ty)? else {
                    return Ok(None);
                };
                if self.world.tys.kind(et) != K::Tuple || self.world.tys.args_of(et).len() != 2 {
                    return Ok(None);
                }
                let k_ty = self.world.tys.arg(et, 0);
                let v_ty = self.world.tys.arg(et, 1);
                let et_lay = self.lay(et)?;
                let idx_var = self.b.declare_var(Type::I64);
                let zero = self.b.iconst(Type::I64, 0);
                let one = self.b.iconst(Type::I64, 1);
                self.b.def_var(idx_var, zero);
                let hdr = self.b.create_block();
                let body = self.b.create_block();
                let done = self.b.create_block();
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(hdr);
                let idx = self.b.use_var(idx_var);
                let more = self.b.icmp(IntCC::Ult, idx, len);
                self.b.brif(more, body, &[], done, &[]);
                self.b.switch_to_block(body);
                let es = self.b.iconst(Type::I64, et_lay.size as u128);
                let off = self.b.binary(BinaryOp::Imul, idx, es);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                let ep = self.b.binary(BinaryOp::Iadd, base, off_p);
                let kp_addr = self.ptr_add(ep, et_lay.offsets[0]);
                let vp_addr = self.ptr_add(ep, et_lay.offsets[1]);
                let kr_ty = self.world.tys.reference(k_ty, false);
                let vr_ty = self.world.tys.reference(v_ty, false);
                let Some((key, None)) = self.fs_path_arg((V::Scalar(kp_addr), kr_ty), os_adt_ty, expr)? else {
                    return crate::unsupported("Command::envs key AsRef<OsStr>", expr);
                };
                let Some((value, None)) = self.fs_path_arg((V::Scalar(vp_addr), vr_ty), os_adt_ty, expr)? else {
                    return crate::unsupported("Command::envs value AsRef<OsStr>", expr);
                };
                let args = [(V::Scalar(env_ptr), env_mut), (key, os_ref), (value, os_ref)];
                self.call_std_non_generic_fn(set_def, &args, Tys::UNIT, expr)?
                    .ok_or(crate::Error::Unsupported("Command::envs set", expr))?;
                let nxt = self.b.binary(BinaryOp::Iadd, idx, one);
                self.b.def_var(idx_var, nxt);
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(done);
                if self.needs_drop(src_ty)? {
                    self.drop_glue(va, src_ty, None)?;
                }
                return Ok(Some(values[0].0));
            }
            if let Some(item_ty) = self.iter_item_ty(src_ty)?
                && self.world.tys.kind(item_ty) == K::Tuple
                && self.world.tys.args_of(item_ty).len() == 2
            {
                let k_ty = self.world.tys.arg(item_ty, 0);
                let v_ty = self.world.tys.arg(item_ty, 1);
                let it_lay = self.lay(item_ty)?;
                let sp = self.spill(src_v, src_ty)?;
                let iter_addr = self.place_addr(sp, src_ty, expr)?;
                let opt_ty = self.world.tys.adt(opt_def, &[item_ty]);
                let hdr = self.b.create_block();
                let body = self.b.create_block();
                let done = self.b.create_block();
                self.b.jump(hdr, &[]);
                self.b.switch_to_block(hdr);
                if let Some(nv) = self.emit_iter_next(iter_addr, src_ty, opt_ty, expr)? {
                    if !self.dead() {
                        let np = self.spill(nv, opt_ty)?;
                        let is_some = self
                            .variant_test(np, opt_ty, some_v)?
                            .ok_or(crate::Error::Unsupported("Option::Some", expr))?;
                        self.b.brif(is_some, body, &[], done, &[]);
                        self.b.switch_to_block(body);
                        let pay_p = self.project_field_any(np, opt_ty, some_v, 0, expr)?;
                        let pay_a = self.place_addr(pay_p, item_ty, expr)?;
                        let ka = self.ptr_add(pay_a, it_lay.offsets[0]);
                        let va = self.ptr_add(pay_a, it_lay.offsets[1]);
                        let k_val = self.read(Place::Mem(ka, None), k_ty)?;
                        let v_val = self.read(Place::Mem(va, None), v_ty)?;
                        if let Some((kp, kl, dk)) = self.extract_as_bytes_arg((k_val, k_ty), expr)?
                            && let Some((vp, vl, dv)) = self.extract_as_bytes_arg((v_val, v_ty), expr)?
                        {
                            let _ = self.call_std_non_generic_fn(
                                set_def,
                                &[(V::Scalar(env_ptr), env_mut), (V::Pair(kp, kl), os_ref), (V::Pair(vp, vl), os_ref)],
                                Tys::UNIT,
                                expr,
                            )?;
                            self.drop_temp_arg(dv)?;
                            self.drop_temp_arg(dk)?;
                        }
                        if !self.dead() {
                            self.b.jump(hdr, &[]);
                        }
                    }
                    self.b.switch_to_block(done);
                    if self.needs_drop(src_ty)? {
                        self.drop_glue(iter_addr, src_ty, None)?;
                    }
                    return Ok(Some(values[0].0));
                }
            }
        }
        let _ = ret_ty;
        Ok(None)
    }

    const MPSC_BOUND: i32 = 56;
    const MPSC_RECEIVER_WAITING: i32 = 64;
    const MPSC_SPACE_GENERATION: u64 = 68;
    const MPSC_HANDOFFS: i32 = 72;
    const MPSC_HEADER_BYTES: u128 = 80;

    fn emit_mpsc_lock(&mut self, chan: Value) {
        let zero32 = self.b.iconst(Type::I32, 0);
        let one32 = self.b.iconst(Type::I32, 1);
        let null_p = self.b.iconst(Type::Ptr, 0);
        let spin_bb = self.b.create_block();
        let wait_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.jump(spin_bb, &[]);
        self.b.switch_to_block(spin_bb);
        let (_, got) = self
            .b
            .atomic_cas(AtomicOrdering::Acquire, AtomicOrdering::Relaxed, chan, zero32, one32);
        self.b.brif(got, done_bb, &[], wait_bb, &[]);
        self.b.switch_to_block(wait_bb);
        self.emit_futex_syscall(chan, 128, one32, null_p);
        self.b.jump(spin_bb, &[]);
        self.b.switch_to_block(done_bb);
    }

    fn emit_mpsc_unlock(&mut self, chan: Value) {
        let zero32 = self.b.iconst(Type::I32, 0);
        let one32 = self.b.iconst(Type::I32, 1);
        let null_p = self.b.iconst(Type::Ptr, 0);
        let _ = self.b.atomic_rmw(RmwOp::Xchg, AtomicOrdering::Release, chan, zero32);
        self.emit_futex_syscall(chan, 129, one32, null_p);
    }

    fn emit_mpsc_notify_all(&mut self, generation: Value) {
        let one = self.b.iconst(Type::I32, 1);
        let all = self.b.iconst(Type::I32, i32::MAX as u128);
        let null = self.b.iconst(Type::Ptr, 0);
        self.b.atomic_rmw(RmwOp::Add, AtomicOrdering::Release, generation, one);
        self.emit_futex_syscall(generation, 129, all, null);
    }

    fn emit_mpsc_wait_sender(&mut self, chan: Value) {
        let generation = self.ptr_add(chan, Self::MPSC_SPACE_GENERATION);
        let observed = self.b.atomic_load(Type::I32, AtomicOrdering::Acquire, generation);
        self.emit_mpsc_unlock(chan);
        let null = self.b.iconst(Type::Ptr, 0);
        self.emit_futex_syscall(generation, 128, observed, null);
        self.emit_mpsc_lock(chan);
    }

    fn emit_mpsc_pop(&mut self, chan: Value, len: Value) {
        let one = self.b.iconst(Type::I64, 1);
        let next = self.b.binary(BinaryOp::Isub, len, one);
        self.b.store(MemFlags::aligned(8), next, chan, 48);
        let bound = self.b.load(Type::I64, MemFlags::aligned(8), chan, Self::MPSC_BOUND);
        let zero = self.b.iconst(Type::I64, 0);
        let rendezvous = self.b.icmp(IntCC::Eq, bound, zero);
        let full = self.b.icmp(IntCC::Eq, len, bound);
        let wake = self.b.binary(BinaryOp::Bor, full, rendezvous);
        let wake_bb = self.b.create_block();
        let done = self.b.create_block();
        self.b.brif(wake, wake_bb, &[], done, &[]);
        self.b.switch_to_block(wake_bb);
        let count = self.b.load(Type::I64, MemFlags::aligned(8), chan, Self::MPSC_HANDOFFS);
        let count = self.b.binary(BinaryOp::Iadd, count, one);
        self.b.store(MemFlags::aligned(8), count, chan, Self::MPSC_HANDOFFS);
        let generation = self.ptr_add(chan, Self::MPSC_SPACE_GENERATION);
        self.emit_mpsc_notify_all(generation);
        self.b.jump(done, &[]);
        self.b.switch_to_block(done);
        self.emit_mpsc_unlock(chan);
    }

    fn try_lower_mpsc_channel(&mut self, ret_ty: Ty, bound: Option<(V, Ty)>) -> R<Option<V>> {
        let Some(alloc_z) = self.alloc_import("__rust_alloc_zeroed") else {
            return Ok(None);
        };
        let tx_ty = self.world.tys.arg(ret_ty, 0);
        let rx_ty = self.world.tys.arg(ret_ty, 1);
        let tx_lay = self.lay(tx_ty)?;
        let rx_lay = self.lay(rx_ty)?;
        if tx_lay.size < 8 || rx_lay.size < 8 {
            return Ok(None);
        }
        let bound = match bound {
            Some((v, ty)) => self.scalar(v, ty)?,
            None => self.b.iconst(Type::I64, u64::MAX as u128),
        };
        let sz = self.b.iconst(Type::I64, Self::MPSC_HEADER_BYTES);
        let al = self.b.iconst(Type::I64, 8);
        let chan = self.b.call(alloc_z, &[sz, al], &[Type::Ptr])[0];
        self.b.store(MemFlags::aligned(8), bound, chan, Self::MPSC_BOUND);
        let one64 = self.b.iconst(Type::I64, 1);
        self.b.store(MemFlags::aligned(8), one64, chan, 8);
        self.b.store(MemFlags::aligned(8), one64, chan, 16);
        let ret_lay = self.lay(ret_ty)?;
        let slot = self.slot(ret_lay.size.max(1), ret_lay.align.max(1))?;
        let zero8 = self.b.iconst(Type::I8, 0);
        let rsz = self.b.iconst(Type::I64, ret_lay.size as u128);
        self.b.memset(slot, zero8, rsz);
        let tx_ptr = self.ptr_add(slot, ret_lay.offsets[0]);
        let rx_ptr = self.ptr_add(slot, ret_lay.offsets[1]);
        self.b.store(MemFlags::aligned(8), chan, tx_ptr, 0);
        self.b.store(MemFlags::aligned(8), chan, rx_ptr, 0);
        self.canonical_owned(slot, ret_ty).map(Some)
    }

    #[allow(clippy::too_many_arguments)]
    fn try_lower_mpsc_method(
        &mut self,
        name: &str,
        ipath: &str,
        values: &[(V, Ty)],
        recv_ty: Ty,
        inner_ty: Ty,
        ret_ty: Ty,
        expr: u32,
    ) -> R<Option<V>> {
        let Some(&elem_ty) = self.world.tys.args_of(inner_ty).first() else {
            return Ok(None);
        };
        let handle_ptr = self.scalar(values[0].0, recv_ty)?;
        let chan = self.b.load(Type::Ptr, MemFlags::aligned(8), handle_ptr, 0);
        let sync = ipath == "std::sync::mpsc::SyncSender";
        let sender = sync || ipath == "std::sync::mpsc::Sender";
        if sender && name == "clone" && values.len() == 1 {
            self.emit_mpsc_lock(chan);
            let senders = self.b.load(Type::I64, MemFlags::aligned(8), chan, 8);
            let one64 = self.b.iconst(Type::I64, 1);
            let ns = self.b.binary(BinaryOp::Iadd, senders, one64);
            self.b.store(MemFlags::aligned(8), ns, chan, 8);
            self.emit_mpsc_unlock(chan);
            let lay = self.lay(ret_ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            let zero8 = self.b.iconst(Type::I8, 0);
            let sz = self.b.iconst(Type::I64, lay.size as u128);
            self.b.memset(slot, zero8, sz);
            self.b.store(MemFlags::aligned(8), chan, slot, 0);
            return self.canonical_owned(slot, ret_ty).map(Some);
        }
        let nonblocking = sync && name == "try_send";
        if sender && (name == "send" || nonblocking) && values.len() == 2 {
            if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Result", true) != Some(self.world.tys.a(ret_ty)) {
                return Ok(None);
            }
            let res_def = self.world.tys.a(ret_ty);
            let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
                return Ok(None);
            };
            let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
                return Ok(None);
            };
            let send_err_ty = self.world.tys.arg(ret_ty, 1);
            let elem_lay = self.lay(elem_ty)?;
            let Some(alloc_fn) = self.alloc_import("__rust_alloc") else {
                return Ok(None);
            };
            let Some(dealloc_fn) = self.alloc_import("__rust_dealloc") else {
                return Ok(None);
            };
            let dest = self.dest(ret_ty)?;
            let val_place = self.spill(values[1].0, elem_ty)?;
            let val_addr = self.place_addr(val_place, elem_ty, expr)?;
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let check = self.b.create_block();
            let ready = self.b.create_block();
            let err_bb = self.b.create_block();
            let join = self.b.create_block();
            self.emit_mpsc_lock(chan);
            self.b.jump(check, &[]);
            self.b.switch_to_block(check);
            let rxs = self.b.load(Type::I64, MemFlags::aligned(8), chan, 16);
            let has_rx = self.b.icmp(IntCC::Ne, rxs, zero64);
            self.b.brif(has_rx, ready, &[], err_bb, &[]);

            self.b.switch_to_block(err_bb);
            self.emit_mpsc_unlock(chan);
            let disconnected = if nonblocking {
                let Some(v) = self.adt_variant_by_name(self.world.tys.a(send_err_ty), "Disconnected") else {
                    return Ok(None);
                };
                v
            } else {
                NONE
            };
            let se_val = self.construct(send_err_ty, disconnected, &[values[1].0])?;
            let ev = self.construct(ret_ty, err_v, &[se_val])?;
            if let Some(d) = dest {
                self.store(d, ev, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(ready);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), chan, 48);
            let mut handoff = None;
            let mut storage_limit = None;
            if sync {
                let bound = self.b.load(Type::I64, MemFlags::aligned(8), chan, Self::MPSC_BOUND);
                let rendezvous = self.b.icmp(IntCC::Eq, bound, zero64);
                let direct_limit = if nonblocking {
                    let waiting = self.b.load(Type::I32, MemFlags::aligned(4), chan, Self::MPSC_RECEIVER_WAITING);
                    self.b.cast(CastOp::Zext, Type::I64, waiting)
                } else {
                    let count = self.b.load(Type::I64, MemFlags::aligned(8), chan, Self::MPSC_HANDOFFS);
                    handoff = Some((rendezvous, count));
                    one64
                };
                let limit = self.b.select(rendezvous, direct_limit, bound);
                storage_limit = Some(limit);
                let room = self.b.icmp(IntCC::Ult, len, limit);
                let push = self.b.create_block();
                let full = self.b.create_block();
                self.b.brif(room, push, &[], full, &[]);
                self.b.switch_to_block(full);
                if nonblocking {
                    self.emit_mpsc_unlock(chan);
                    let Some(v) = self.adt_variant_by_name(self.world.tys.a(send_err_ty), "Full") else {
                        return Ok(None);
                    };
                    let full = self.construct(send_err_ty, v, &[values[1].0])?;
                    let ev = self.construct(ret_ty, err_v, &[full])?;
                    if let Some(d) = dest {
                        self.store(d, ev, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                } else {
                    self.emit_mpsc_wait_sender(chan);
                    self.b.jump(check, &[]);
                }
                self.b.switch_to_block(push);
            }
            let cap = self.b.load(Type::I64, MemFlags::aligned(8), chan, 32);
            if elem_lay.size > 0 {
                let need_grow = self.b.icmp(IntCC::Eq, len, cap);
                let grow_bb = self.b.create_block();
                let push_bb = self.b.create_block();
                self.b.brif(need_grow, grow_bb, &[], push_bb, &[]);

                self.b.switch_to_block(grow_bb);
                let old_buf = self.b.load(Type::Ptr, MemFlags::aligned(8), chan, 24);
                let old_head = self.b.load(Type::I64, MemFlags::aligned(8), chan, 40);
                let init_cap = self.b.iconst(Type::I64, 8);
                let two64 = self.b.iconst(Type::I64, 2);
                let cap_zero = self.b.icmp(IntCC::Eq, cap, zero64);
                let dbl = self.b.binary(BinaryOp::Imul, cap, two64);
                let growth = self.b.select(cap_zero, init_cap, dbl);
                let new_cap = if let Some(limit) = storage_limit {
                    let exceeds = self.b.icmp(IntCC::Ugt, growth, limit);
                    self.b.select(exceeds, limit, growth)
                } else {
                    growth
                };
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let new_bytes = self.b.binary(BinaryOp::Imul, new_cap, es);
                let al = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
                let new_buf = self.b.call(alloc_fn, &[new_bytes, al], &[Type::Ptr])[0];
                let copy_bb = self.b.create_block();
                let after_copy = self.b.create_block();
                let has_old = self.b.icmp(IntCC::Ne, cap, zero64);
                self.b.brif(has_old, copy_bb, &[], after_copy, &[]);

                self.b.switch_to_block(copy_bb);
                let first_cnt = self.b.binary(BinaryOp::Isub, cap, old_head);
                let first_bytes = self.b.binary(BinaryOp::Imul, first_cnt, es);
                let head_off = self.b.binary(BinaryOp::Imul, old_head, es);
                let head_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, head_off);
                let src1 = self.b.binary(BinaryOp::Iadd, old_buf, head_off_p);
                self.b.memcpy(new_buf, src1, first_bytes);
                let rem_cnt = old_head;
                let has_rem = self.b.icmp(IntCC::Ne, rem_cnt, zero64);
                let cp2_bb = self.b.create_block();
                let free_old_bb = self.b.create_block();
                self.b.brif(has_rem, cp2_bb, &[], free_old_bb, &[]);
                self.b.switch_to_block(cp2_bb);
                let fb_p = self.b.cast(CastOp::Bitcast, Type::Ptr, first_bytes);
                let dst2 = self.b.binary(BinaryOp::Iadd, new_buf, fb_p);
                let rem_bytes = self.b.binary(BinaryOp::Imul, rem_cnt, es);
                self.b.memcpy(dst2, old_buf, rem_bytes);
                self.b.jump(free_old_bb, &[]);
                self.b.switch_to_block(free_old_bb);
                let old_bytes = self.b.binary(BinaryOp::Imul, cap, es);
                self.b.call(dealloc_fn, &[old_buf, old_bytes, al], &[]);
                self.b.jump(after_copy, &[]);

                self.b.switch_to_block(after_copy);
                self.b.store(MemFlags::aligned(8), new_buf, chan, 24);
                self.b.store(MemFlags::aligned(8), new_cap, chan, 32);
                self.b.store(MemFlags::aligned(8), zero64, chan, 40);
                self.b.jump(push_bb, &[]);

                self.b.switch_to_block(push_bb);
                let buf = self.b.load(Type::Ptr, MemFlags::aligned(8), chan, 24);
                let cur_cap = self.b.load(Type::I64, MemFlags::aligned(8), chan, 32);
                let head = self.b.load(Type::I64, MemFlags::aligned(8), chan, 40);
                let sum = self.b.binary(BinaryOp::Iadd, head, len);
                let wrap = self.b.icmp(IntCC::Uge, sum, cur_cap);
                let wrapped = self.b.binary(BinaryOp::Isub, sum, cur_cap);
                let tail = self.b.select(wrap, wrapped, sum);
                let es2 = self.b.iconst(Type::I64, elem_lay.size as u128);
                let toff = self.b.binary(BinaryOp::Imul, tail, es2);
                let toff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, toff);
                let dst = self.b.binary(BinaryOp::Iadd, buf, toff_p);
                self.b.memcpy(dst, val_addr, es2);
            }
            let new_len = self.b.binary(BinaryOp::Iadd, len, one64);
            self.b.store(MemFlags::aligned(8), new_len, chan, 48);
            let notify_ptr = self.ptr_add(chan, 4);
            let one32 = self.b.iconst(Type::I32, 1);
            let _ = self.b.atomic_rmw(RmwOp::Add, AtomicOrdering::Release, notify_ptr, one32);
            let null_p = self.b.iconst(Type::Ptr, 0);
            self.emit_futex_syscall(notify_ptr, 129, one32, null_p);
            if let Some((rendezvous, before)) = handoff {
                let wait = self.b.create_block();
                let pending = self.b.create_block();
                let sent = self.b.create_block();
                self.b.brif(rendezvous, wait, &[], sent, &[]);
                self.b.switch_to_block(wait);
                self.emit_mpsc_wait_sender(chan);
                let after = self.b.load(Type::I64, MemFlags::aligned(8), chan, Self::MPSC_HANDOFFS);
                let consumed = self.b.icmp(IntCC::Ne, before, after);
                self.b.brif(consumed, sent, &[], pending, &[]);
                self.b.switch_to_block(pending);
                let rxs = self.b.load(Type::I64, MemFlags::aligned(8), chan, 16);
                let connected = self.b.icmp(IntCC::Ne, rxs, zero64);
                self.b.brif(connected, wait, &[], err_bb, &[]);
                self.b.switch_to_block(sent);
            }
            self.emit_mpsc_unlock(chan);
            let ov = self.construct(ret_ty, ok_v, &[V::Zst])?;
            if let Some(d) = dest {
                self.store(d, ov, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }
        if ipath == "std::sync::mpsc::Receiver" && matches!(name, "recv" | "try_recv") && values.len() == 1 {
            if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Result", true) != Some(self.world.tys.a(ret_ty)) {
                return Ok(None);
            }
            let res_def = self.world.tys.a(ret_ty);
            let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
                return Ok(None);
            };
            let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
                return Ok(None);
            };
            let elem_lay = self.lay(elem_ty)?;
            let dest = self.dest(ret_ty)?;
            let out_slot = self.slot(elem_lay.size.max(1), elem_lay.align.max(1))?;
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let null_p = self.b.iconst(Type::Ptr, 0);
            let notify_ptr = self.ptr_add(chan, 4);

            let loop_bb = self.b.create_block();
            let pop_bb = self.b.create_block();
            let empty_bb = self.b.create_block();
            let err_bb = self.b.create_block();
            let wait_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.jump(loop_bb, &[]);

            self.b.switch_to_block(loop_bb);
            self.emit_mpsc_lock(chan);
            let idle = self.b.iconst(Type::I32, 0);
            self.b.store(MemFlags::aligned(4), idle, chan, Self::MPSC_RECEIVER_WAITING);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), chan, 48);
            let has_item = self.b.icmp(IntCC::Ne, len, zero64);
            self.b.brif(has_item, pop_bb, &[], empty_bb, &[]);

            self.b.switch_to_block(pop_bb);
            if elem_lay.size > 0 {
                let buf = self.b.load(Type::Ptr, MemFlags::aligned(8), chan, 24);
                let cap = self.b.load(Type::I64, MemFlags::aligned(8), chan, 32);
                let head = self.b.load(Type::I64, MemFlags::aligned(8), chan, 40);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let hoff = self.b.binary(BinaryOp::Imul, head, es);
                let hoff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, hoff);
                let src = self.b.binary(BinaryOp::Iadd, buf, hoff_p);
                self.b.memcpy(out_slot, src, es);
                let nh = self.b.binary(BinaryOp::Iadd, head, one64);
                let wrap = self.b.icmp(IntCC::Eq, nh, cap);
                let next_head = self.b.select(wrap, zero64, nh);
                self.b.store(MemFlags::aligned(8), next_head, chan, 40);
            }
            self.emit_mpsc_pop(chan, len);
            let item_v = self.canonical_owned(out_slot, elem_ty)?;
            let ov = self.construct(ret_ty, ok_v, &[item_v])?;
            if let Some(d) = dest {
                self.store(d, ov, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(empty_bb);
            let senders = self.b.load(Type::I64, MemFlags::aligned(8), chan, 8);
            let closed = self.b.icmp(IntCC::Eq, senders, zero64);
            self.b.brif(closed, err_bb, &[], wait_bb, &[]);
            if name == "try_recv" {
                let err_ty = self.world.tys.arg(ret_ty, 1);
                for (block, variant) in [(err_bb, "Disconnected"), (wait_bb, "Empty")] {
                    self.b.switch_to_block(block);
                    self.emit_mpsc_unlock(chan);
                    let Some(v) = self.adt_variant_by_name(self.world.tys.a(err_ty), variant) else {
                        return Ok(None);
                    };
                    let error = self.construct(err_ty, v, &[])?;
                    let ev = self.construct(ret_ty, err_v, &[error])?;
                    if let Some(d) = dest {
                        self.store(d, ev, ret_ty)?;
                    }
                    self.b.jump(join, &[]);
                }
            } else {
                self.b.switch_to_block(err_bb);
                self.emit_mpsc_unlock(chan);
                let ev = self.construct(ret_ty, err_v, &[V::Zst])?;
                if let Some(d) = dest {
                    self.store(d, ev, ret_ty)?;
                }
                self.b.jump(join, &[]);
                self.b.switch_to_block(wait_bb);
                let waiting = self.b.iconst(Type::I32, 1);
                self.b.store(MemFlags::aligned(4), waiting, chan, Self::MPSC_RECEIVER_WAITING);
                let cur_gen = self.b.atomic_load(Type::I32, AtomicOrdering::Acquire, notify_ptr);
                self.emit_mpsc_unlock(chan);
                self.emit_futex_syscall(notify_ptr, 128, cur_gen, null_p);
                self.b.jump(loop_bb, &[]);
            }

            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }
        if ipath == "std::sync::mpsc::Receiver" && name == "recv_timeout" && values.len() == 2 {
            if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Result", true) != Some(self.world.tys.a(ret_ty)) {
                return Ok(None);
            }
            let res_def = self.world.tys.a(ret_ty);
            let Some(ok_v) = self.adt_variant_by_name(res_def, "Ok") else {
                return Ok(None);
            };
            let Some(err_v) = self.adt_variant_by_name(res_def, "Err") else {
                return Ok(None);
            };
            let err_ty = self.world.tys.arg(ret_ty, 1);
            if self.world.tys.kind(err_ty) != K::Adt {
                return Ok(None);
            }
            let err_adt = self.world.tys.a(err_ty);
            let Some(timeout_v) = self.adt_variant_by_name(err_adt, "Timeout") else {
                return Ok(None);
            };
            let Some(disconn_v) = self.adt_variant_by_name(err_adt, "Disconnected") else {
                return Ok(None);
            };
            let dur_ty = values[1].1;
            let Some((secs_off, _)) = self.field_offset_by_name(dur_ty, "secs")? else {
                return Ok(None);
            };
            let Some((nanos_off, _)) = self.field_offset_by_name(dur_ty, "nanos")? else {
                return Ok(None);
            };
            let d_place = self.spill(values[1].0, dur_ty)?;
            let d_addr = self.place_addr(d_place, dur_ty, expr)?;
            let secs = self.b.load(Type::I64, MemFlags::aligned(8), d_addr, secs_off as i32);
            let nanos32 = self.b.load(Type::I32, MemFlags::aligned(4), d_addr, nanos_off as i32);
            let nanos = self.b.cast(CastOp::Zext, Type::I64, nanos32);
            let ts_slot = self.slot(16, 8)?;
            self.b.store(MemFlags::aligned(8), secs, ts_slot, 0);
            self.b.store(MemFlags::aligned(8), nanos, ts_slot, 8);

            let elem_lay = self.lay(elem_ty)?;
            let dest = self.dest(ret_ty)?;
            let out_slot = self.slot(elem_lay.size.max(1), elem_lay.align.max(1))?;
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let notify_ptr = self.ptr_add(chan, 4);
            let waited_var = self.b.declare_var(Type::I8);
            let z8 = self.b.iconst(Type::I8, 0);
            let o8 = self.b.iconst(Type::I8, 1);
            self.b.def_var(waited_var, z8);

            let loop_bb = self.b.create_block();
            let pop_bb = self.b.create_block();
            let empty_bb = self.b.create_block();
            let disconn_bb = self.b.create_block();
            let check_to_bb = self.b.create_block();
            let timeout_bb = self.b.create_block();
            let wait_bb = self.b.create_block();
            let join = self.b.create_block();
            self.b.jump(loop_bb, &[]);

            self.b.switch_to_block(loop_bb);
            self.emit_mpsc_lock(chan);
            let idle = self.b.iconst(Type::I32, 0);
            self.b.store(MemFlags::aligned(4), idle, chan, Self::MPSC_RECEIVER_WAITING);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), chan, 48);
            let has_item = self.b.icmp(IntCC::Ne, len, zero64);
            self.b.brif(has_item, pop_bb, &[], empty_bb, &[]);

            self.b.switch_to_block(pop_bb);
            if elem_lay.size > 0 {
                let buf = self.b.load(Type::Ptr, MemFlags::aligned(8), chan, 24);
                let cap = self.b.load(Type::I64, MemFlags::aligned(8), chan, 32);
                let head = self.b.load(Type::I64, MemFlags::aligned(8), chan, 40);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let hoff = self.b.binary(BinaryOp::Imul, head, es);
                let hoff_p = self.b.cast(CastOp::Bitcast, Type::Ptr, hoff);
                let src = self.b.binary(BinaryOp::Iadd, buf, hoff_p);
                self.b.memcpy(out_slot, src, es);
                let nh = self.b.binary(BinaryOp::Iadd, head, one64);
                let wrap = self.b.icmp(IntCC::Eq, nh, cap);
                let next_head = self.b.select(wrap, zero64, nh);
                self.b.store(MemFlags::aligned(8), next_head, chan, 40);
            }
            self.emit_mpsc_pop(chan, len);
            let item_v = self.canonical_owned(out_slot, elem_ty)?;
            let ov = self.construct(ret_ty, ok_v, &[item_v])?;
            if let Some(d) = dest {
                self.store(d, ov, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(empty_bb);
            let senders = self.b.load(Type::I64, MemFlags::aligned(8), chan, 8);
            let closed = self.b.icmp(IntCC::Eq, senders, zero64);
            self.b.brif(closed, disconn_bb, &[], check_to_bb, &[]);

            self.b.switch_to_block(disconn_bb);
            self.emit_mpsc_unlock(chan);
            let dv = self.construct(err_ty, disconn_v, &[])?;
            let ev = self.construct(ret_ty, err_v, &[dv])?;
            if let Some(d) = dest {
                self.store(d, ev, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(check_to_bb);
            let already = self.b.use_var(waited_var);
            let secs_zero = self.b.icmp(IntCC::Eq, secs, zero64);
            let nanos_zero = self.b.icmp(IntCC::Eq, nanos, zero64);
            let is_zero_dur = self.b.binary(BinaryOp::Band, secs_zero, nanos_zero);
            let should_to = self.b.binary(BinaryOp::Bor, already, is_zero_dur);
            self.b.brif(should_to, timeout_bb, &[], wait_bb, &[]);

            self.b.switch_to_block(timeout_bb);
            self.emit_mpsc_unlock(chan);
            let tv = self.construct(err_ty, timeout_v, &[])?;
            let ev = self.construct(ret_ty, err_v, &[tv])?;
            if let Some(d) = dest {
                self.store(d, ev, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(wait_bb);
            let waiting = self.b.iconst(Type::I32, 1);
            self.b.store(MemFlags::aligned(4), waiting, chan, Self::MPSC_RECEIVER_WAITING);
            let cur_gen = self.b.atomic_load(Type::I32, AtomicOrdering::Acquire, notify_ptr);
            self.emit_mpsc_unlock(chan);
            let rc = self.emit_futex_syscall(notify_ptr, 128, cur_gen, ts_slot);
            let neg_one = self.b.iconst(Type::I64, (-1i64) as u64 as u128);
            let is_err = self.b.icmp(IntCC::Eq, rc, neg_one);
            let err_check_bb = self.b.create_block();
            self.b.brif(is_err, err_check_bb, &[], loop_bb, &[]);

            self.b.switch_to_block(err_check_bb);
            let errno_fn = self.ctx.get_or_declare_func(
                self.module,
                "__errno_location",
                Signature::new(&[], &[Type::Ptr]),
                Linkage::Import,
                Visibility::Default,
            );
            let ep = self.b.call(errno_fn, &[], &[Type::Ptr])[0];
            let err_no = self.b.load(Type::I32, MemFlags::aligned(4), ep, 0);
            let etimedout = self.b.iconst(Type::I32, 110);
            let is_to = self.b.icmp(IntCC::Eq, err_no, etimedout);
            let next_w = self.b.select(is_to, o8, z8);
            self.b.def_var(waited_var, next_w);
            self.b.jump(loop_bb, &[]);

            self.b.switch_to_block(join);
            return match dest {
                Some(d) => self.read(d, ret_ty).map(Some),
                None => Ok(Some(V::Zst)),
            };
        }
        Ok(None)
    }

    fn try_drop_mpsc_handle(&mut self, addr: Value, ty: Ty, is_sender: bool, state: &mut super::stdlib::DropState) -> R<bool> {
        let Some(&elem_ty) = self.world.tys.args_of(ty).first() else {
            return Ok(false);
        };
        let Some(dealloc_fn) = self.alloc_import("__rust_dealloc") else {
            return Ok(false);
        };
        let chan = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
        let null_p = self.b.iconst(Type::Ptr, 0);
        let non_null = self.b.icmp(IntCC::Ne, chan, null_p);
        let drop_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(non_null, drop_bb, &[], done_bb, &[]);

        self.b.switch_to_block(drop_bb);
        self.b.store(MemFlags::aligned(8), null_p, addr, 0);
        self.emit_mpsc_lock(chan);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let cnt_off = if is_sender { 8i32 } else { 16i32 };
        let other_off = if is_sender { 16i32 } else { 8i32 };
        let cur = self.b.load(Type::I64, MemFlags::aligned(8), chan, cnt_off);
        let next = self.b.binary(BinaryOp::Isub, cur, one64);
        self.b.store(MemFlags::aligned(8), next, chan, cnt_off);
        let other = self.b.load(Type::I64, MemFlags::aligned(8), chan, other_off);
        let my_zero = self.b.icmp(IntCC::Eq, next, zero64);
        let other_zero = self.b.icmp(IntCC::Eq, other, zero64);
        let free_both = self.b.binary(BinaryOp::Band, my_zero, other_zero);
        let free_bb = self.b.create_block();
        let keep_bb = self.b.create_block();
        if is_sender {
            self.b.brif(free_both, free_bb, &[], keep_bb, &[]);
            self.b.switch_to_block(keep_bb);
            let wake_bb = self.b.create_block();
            let unlock_bb = self.b.create_block();
            self.b.brif(my_zero, wake_bb, &[], unlock_bb, &[]);
            self.b.switch_to_block(wake_bb);
            let notify_ptr = self.ptr_add(chan, 4);
            self.emit_mpsc_notify_all(notify_ptr);
            self.b.jump(unlock_bb, &[]);
            self.b.switch_to_block(unlock_bb);
            self.emit_mpsc_unlock(chan);
            self.b.jump(done_bb, &[]);
        } else {
            let buf = self.b.load(Type::Ptr, MemFlags::aligned(8), chan, 24);
            let cap = self.b.load(Type::I64, MemFlags::aligned(8), chan, 32);
            let head = self.b.load(Type::I64, MemFlags::aligned(8), chan, 40);
            let len = self.b.load(Type::I64, MemFlags::aligned(8), chan, 48);
            let bound = self.b.load(Type::I64, MemFlags::aligned(8), chan, Self::MPSC_BOUND);
            let pending = self.b.icmp(IntCC::Eq, bound, zero64);
            let owned = self.b.select(pending, zero64, len);
            self.b.store(MemFlags::aligned(8), null_p, chan, 24);
            self.b.store(MemFlags::aligned(8), zero64, chan, 32);
            self.b.store(MemFlags::aligned(8), zero64, chan, 48);
            let generation = self.ptr_add(chan, Self::MPSC_SPACE_GENERATION);
            self.emit_mpsc_notify_all(generation);
            self.emit_mpsc_unlock(chan);
            self.emit_drop_mpsc_buffer(buf, cap, head, owned, elem_ty, state)?;
            self.b.brif(free_both, free_bb, &[], keep_bb, &[]);
            self.b.switch_to_block(keep_bb);
            self.b.jump(done_bb, &[]);
        }
        self.b.switch_to_block(free_bb);
        let hsz = self.b.iconst(Type::I64, Self::MPSC_HEADER_BYTES);
        let hal = self.b.iconst(Type::I64, 8);
        self.b.call(dealloc_fn, &[chan, hsz, hal], &[]);
        self.b.jump(done_bb, &[]);
        self.b.switch_to_block(done_bb);
        Ok(true)
    }

    fn emit_drop_mpsc_buffer(&mut self, buf: Value, cap: Value, head: Value, len: Value, elem_ty: Ty, state: &mut DropState) -> R<()> {
        let dealloc_fn = self.alloc_import("__rust_dealloc").expect("checked by mpsc handle drop");
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let elem_lay = self.lay(elem_ty)?;
        if self.needs_drop(elem_ty)? {
            let idx_var = self.b.declare_var(Type::I64);
            self.b.def_var(idx_var, zero64);
            let lhdr = self.b.create_block();
            let lbody = self.b.create_block();
            let ldone = self.b.create_block();
            self.b.jump(lhdr, &[]);
            self.b.switch_to_block(lhdr);
            let i = self.b.use_var(idx_var);
            let more = self.b.icmp(IntCC::Ult, i, len);
            self.b.brif(more, lbody, &[], ldone, &[]);
            self.b.switch_to_block(lbody);
            let ep = if elem_lay.size == 0 {
                self.b.iconst(Type::Ptr, elem_lay.align.max(1) as u128)
            } else {
                let sum = self.b.binary(BinaryOp::Iadd, head, i);
                let wrap = self.b.icmp(IntCC::Uge, sum, cap);
                let wrapped = self.b.binary(BinaryOp::Isub, sum, cap);
                let index = self.b.select(wrap, wrapped, sum);
                let es = self.b.iconst(Type::I64, elem_lay.size as u128);
                let off = self.b.binary(BinaryOp::Imul, index, es);
                let off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, off);
                self.b.binary(BinaryOp::Iadd, buf, off_p)
            };
            state.depth += 1;
            self.drop_glue_depth(ep, elem_ty, state)?;
            state.depth -= 1;
            if !self.dead() {
                let next = self.b.binary(BinaryOp::Iadd, i, one64);
                self.b.def_var(idx_var, next);
                self.b.jump(lhdr, &[]);
            }
            self.b.switch_to_block(ldone);
        }
        if elem_lay.size > 0 {
            let has_buf = self.b.icmp(IntCC::Ne, cap, zero64);
            let fb_bb = self.b.create_block();
            let after_fb = self.b.create_block();
            self.b.brif(has_buf, fb_bb, &[], after_fb, &[]);
            self.b.switch_to_block(fb_bb);
            let es = self.b.iconst(Type::I64, elem_lay.size as u128);
            let bytes = self.b.binary(BinaryOp::Imul, cap, es);
            let al = self.b.iconst(Type::I64, elem_lay.align.max(1) as u128);
            self.b.call(dealloc_fn, &[buf, bytes, al], &[]);
            self.b.jump(after_fb, &[]);
            self.b.switch_to_block(after_fb);
        }
        Ok(())
    }

    fn try_drop_raw_into_iter(&mut self, addr: Value, ty: Ty, state: &mut super::stdlib::DropState) -> R<bool> {
        let Some((it_off, raw_iter_ty)) = self.field_offset_by_name(ty, "iter")? else {
            return Ok(false);
        };
        let Some((al_off, alloc_opt_ty)) = self.field_offset_by_name(ty, "allocation")? else {
            return Ok(false);
        };
        let Some(dealloc_fn) = self.alloc_import("__rust_dealloc") else {
            return Ok(false);
        };
        let Some(opt_def) = self.world.prelude_def("Option", true) else {
            return Ok(false);
        };
        let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
            return Ok(false);
        };
        let kv_ty = self.world.tys.arg(raw_iter_ty, 0);
        if self.needs_drop(kv_ty)? {
            let Some((rir_rel, raw_range_ty)) = self.field_offset_by_name(raw_iter_ty, "iter")? else {
                return Ok(false);
            };
            let Some((cg_rel, cg_ty)) = self.field_offset_by_name(raw_range_ty, "current_group")? else {
                return Ok(false);
            };
            let Some((data_rel, _)) = self.field_offset_by_name(raw_range_ty, "data")? else {
                return Ok(false);
            };
            let Some((nc_rel, _)) = self.field_offset_by_name(raw_range_ty, "next_ctrl")? else {
                return Ok(false);
            };
            let Some((end_rel, _)) = self.field_offset_by_name(raw_range_ty, "end")? else {
                return Ok(false);
            };
            let cg_lay = self.lay(cg_ty)?;
            if cg_lay.size != 2 && cg_lay.size != 8 {
                return Ok(false);
            }
            let kv_lay = self.lay(kv_ty)?;
            let rir_base = it_off + rir_rel;
            let cg_off = rir_base + cg_rel;
            let data_off = rir_base + data_rel;
            let nc_off = rir_base + nc_rel;
            let end_off = rir_base + end_rel;
            let width: u64 = if cg_lay.size == 2 { 16 } else { 8 };
            let w_v = self.b.iconst(Type::I64, width as u128);
            let zero64 = self.b.iconst(Type::I64, 0);
            let one64 = self.b.iconst(Type::I64, 1);
            let cg_var = self.b.declare_var(Type::I64);
            let init_cg = if cg_lay.size == 2 {
                let v16 = self.b.load(Type::I16, MemFlags::aligned(2), addr, cg_off as i32);
                self.b.cast(CastOp::Zext, Type::I64, v16)
            } else {
                self.b.load(Type::I64, MemFlags::aligned(8), addr, cg_off as i32)
            };
            self.b.def_var(cg_var, init_cg);
            let hdr = self.b.create_block();
            let drop_item = self.b.create_block();
            let advance = self.b.create_block();
            let load_grp = self.b.create_block();
            let after_items = self.b.create_block();
            self.b.jump(hdr, &[]);

            self.b.switch_to_block(hdr);
            let cg = self.b.use_var(cg_var);
            let has_bit = self.b.icmp(IntCC::Ne, cg, zero64);
            self.b.brif(has_bit, drop_item, &[], advance, &[]);

            self.b.switch_to_block(advance);
            let next_ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, nc_off as i32);
            let end_ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, end_off as i32);
            let at_end = self.b.icmp(IntCC::Uge, next_ctrl, end_ctrl);
            self.b.brif(at_end, after_items, &[], load_grp, &[]);

            self.b.switch_to_block(load_grp);
            let new_cg = self.emit_build_ctrl_bitmask(next_ctrl, w_v, cg_lay.size);
            let w_p = self.b.cast(CastOp::Bitcast, Type::Ptr, w_v);
            let next_ctrl2 = self.b.binary(BinaryOp::Iadd, next_ctrl, w_p);
            self.b.store(MemFlags::aligned(8), next_ctrl2, addr, nc_off as i32);
            let cur_data = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, data_off as i32);
            if kv_lay.size > 0 {
                let step_b = self.b.iconst(Type::Ptr, (width * kv_lay.size) as u128);
                let next_data = self.b.binary(BinaryOp::Isub, cur_data, step_b);
                self.b.store(MemFlags::aligned(8), next_data, addr, data_off as i32);
            }
            self.b.def_var(cg_var, new_cg);
            self.b.jump(hdr, &[]);

            self.b.switch_to_block(drop_item);
            let cg_y = self.b.use_var(cg_var);
            let bit_pos = self.b.unary(nanorust_ir::UnaryOp::Ctz, cg_y);
            let cg_m1 = self.b.binary(BinaryOp::Isub, cg_y, one64);
            let cg_rem = self.b.binary(BinaryOp::Band, cg_y, cg_m1);
            self.b.def_var(cg_var, cg_rem);
            let idx = if cg_lay.size == 2 {
                bit_pos
            } else {
                let three64 = self.b.iconst(Type::I64, 3);
                self.b.binary(BinaryOp::Ushr, bit_pos, three64)
            };
            let data_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, data_off as i32);
            let bptr = self.emit_bucket_ptr(data_ptr, idx, kv_lay.size);
            state.depth += 1;
            self.drop_glue_depth(bptr, kv_ty, state)?;
            state.depth -= 1;
            if !self.dead() {
                self.b.jump(hdr, &[]);
            }
            self.b.switch_to_block(after_items);
        }
        if let Some(&tup_ty) = self.world.tys.args_of(alloc_opt_ty).first()
            && self.world.tys.kind(tup_ty) == K::Tuple
            && self.world.tys.args_of(tup_ty).len() == 2
        {
            let alloc_place = Place::Mem(self.ptr_add(addr, al_off), None);
            let free_bb = self.b.create_block();
            let done_bb = self.b.create_block();
            if let Some(cond) = self.variant_test(alloc_place, alloc_opt_ty, some_v)? {
                self.b.brif(cond, free_bb, &[], done_bb, &[]);
            } else {
                self.b.jump(free_bb, &[]);
            }
            self.b.switch_to_block(free_bb);
            let tp = self.project_field_any(alloc_place, alloc_opt_ty, some_v, 0, 0)?;
            let taddr = self.place_addr(tp, tup_ty, 0)?;
            let (tup_lay, tup_ftys) = self.field_layout(tup_ty, NONE)?;
            let base_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), taddr, tup_lay.offsets[0] as i32);
            let lay_ty = tup_ftys[1];
            let l_addr = self.ptr_add(taddr, tup_lay.offsets[1]);
            let (sz, al) = if let Some((sz_off, _)) = self.field_offset_by_name(lay_ty, "size")?
                && let Some((al_off, _)) = self.field_offset_by_name(lay_ty, "align")?
            {
                (
                    self.b.load(Type::I64, MemFlags::aligned(8), l_addr, sz_off as i32),
                    self.b.load(Type::I64, MemFlags::aligned(8), l_addr, al_off as i32),
                )
            } else {
                (
                    self.b.load(Type::I64, MemFlags::aligned(8), l_addr, 0),
                    self.b.load(Type::I64, MemFlags::aligned(8), l_addr, 8),
                )
            };
            self.b.call(dealloc_fn, &[base_ptr, sz, al], &[]);
            self.b.jump(done_bb, &[]);
            self.b.switch_to_block(done_bb);
        }
        Ok(true)
    }

    fn try_drop_raw_drain(&mut self, addr: Value, ty: Ty, state: &mut super::stdlib::DropState) -> R<bool> {
        let Some((it_off, raw_iter_ty)) = self.field_offset_by_name(ty, "iter")? else {
            return Ok(false);
        };
        let Some((rir_rel, raw_range_ty)) = self.field_offset_by_name(raw_iter_ty, "iter")? else {
            return Ok(false);
        };
        let Some((items_rel, _)) = self.field_offset_by_name(raw_iter_ty, "items")? else {
            return Ok(false);
        };
        let Some((cg_rel, cg_ty)) = self.field_offset_by_name(raw_range_ty, "current_group")? else {
            return Ok(false);
        };
        let Some((data_rel, _)) = self.field_offset_by_name(raw_range_ty, "data")? else {
            return Ok(false);
        };
        let Some((nc_rel, _)) = self.field_offset_by_name(raw_range_ty, "next_ctrl")? else {
            return Ok(false);
        };
        let Some((end_rel, _)) = self.field_offset_by_name(raw_range_ty, "end")? else {
            return Ok(false);
        };
        let cg_lay = self.lay(cg_ty)?;
        if cg_lay.size != 2 && cg_lay.size != 8 {
            return Ok(false);
        }
        let kv_ty = self.world.tys.arg(raw_iter_ty, 0);
        let kv_lay = self.lay(kv_ty)?;
        let rir_base = it_off + rir_rel;
        let cg_off = rir_base + cg_rel;
        let data_off = rir_base + data_rel;
        let nc_off = rir_base + nc_rel;
        let end_off = rir_base + end_rel;
        let items_off = it_off + items_rel;
        let width: u64 = if cg_lay.size == 2 { 16 } else { 8 };
        let w_v = self.b.iconst(Type::I64, width as u128);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let empty_b = self.b.iconst(Type::I8, 0xff);
        let cg_var = self.b.declare_var(Type::I64);
        let init_cg = if cg_lay.size == 2 {
            let v16 = self.b.load(Type::I16, MemFlags::aligned(2), addr, cg_off as i32);
            self.b.cast(CastOp::Zext, Type::I64, v16)
        } else {
            self.b.load(Type::I64, MemFlags::aligned(8), addr, cg_off as i32)
        };
        self.b.def_var(cg_var, init_cg);
        let hdr = self.b.create_block();
        let drop_item = self.b.create_block();
        let advance = self.b.create_block();
        let load_grp = self.b.create_block();
        let done = self.b.create_block();
        self.b.jump(hdr, &[]);

        self.b.switch_to_block(hdr);
        let cg = self.b.use_var(cg_var);
        let has_bit = self.b.icmp(IntCC::Ne, cg, zero64);
        self.b.brif(has_bit, drop_item, &[], advance, &[]);

        self.b.switch_to_block(advance);
        let next_ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, nc_off as i32);
        let end_ctrl = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, end_off as i32);
        let at_end = self.b.icmp(IntCC::Uge, next_ctrl, end_ctrl);
        self.b.brif(at_end, done, &[], load_grp, &[]);

        self.b.switch_to_block(load_grp);
        let new_cg = self.emit_build_ctrl_bitmask(next_ctrl, w_v, cg_lay.size);
        self.b.memset(next_ctrl, empty_b, w_v);
        let w_p = self.b.cast(CastOp::Bitcast, Type::Ptr, w_v);
        let next_ctrl2 = self.b.binary(BinaryOp::Iadd, next_ctrl, w_p);
        self.b.store(MemFlags::aligned(8), next_ctrl2, addr, nc_off as i32);
        let cur_data = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, data_off as i32);
        if kv_lay.size > 0 {
            let step_b = self.b.iconst(Type::Ptr, (width * kv_lay.size) as u128);
            let next_data = self.b.binary(BinaryOp::Isub, cur_data, step_b);
            self.b.store(MemFlags::aligned(8), next_data, addr, data_off as i32);
        }
        self.b.def_var(cg_var, new_cg);
        self.b.jump(hdr, &[]);

        self.b.switch_to_block(drop_item);
        let cg_y = self.b.use_var(cg_var);
        let bit_pos = self.b.unary(nanorust_ir::UnaryOp::Ctz, cg_y);
        let cg_m1 = self.b.binary(BinaryOp::Isub, cg_y, one64);
        let cg_rem = self.b.binary(BinaryOp::Band, cg_y, cg_m1);
        self.b.def_var(cg_var, cg_rem);
        if self.needs_drop(kv_ty)? {
            let data = self.b.load(Type::Ptr, MemFlags::aligned(8), addr, data_off as i32);
            let idx = if cg_lay.size == 2 {
                bit_pos
            } else {
                let three = self.b.iconst(Type::I64, 3);
                self.b.binary(BinaryOp::Ushr, bit_pos, three)
            };
            let bptr = if kv_lay.size == 0 {
                data
            } else {
                let kvs = self.b.iconst(Type::I64, kv_lay.size as u128);
                let idx_p1 = self.b.binary(BinaryOp::Iadd, idx, one64);
                let byte_off = self.b.binary(BinaryOp::Imul, idx_p1, kvs);
                let byte_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, byte_off);
                self.b.binary(BinaryOp::Isub, data, byte_off_p)
            };
            state.depth += 1;
            self.drop_glue_depth(bptr, kv_ty, state)?;
            state.depth -= 1;
        }
        if !self.dead() {
            self.b.jump(hdr, &[]);
        }

        self.b.switch_to_block(done);
        self.b.store(MemFlags::aligned(8), zero64, addr, items_off as i32);
        Ok(true)
    }
}
