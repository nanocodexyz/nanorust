use super::*;

const BTREE_B: u64 = 6;
const BTREE_CAP: u64 = 2 * BTREE_B - 1;
const BTREE_MIN_LEN: u64 = BTREE_B - 1;
const BTREE_MID: u64 = 5;

#[derive(Clone, Copy)]
pub(super) enum BTreeComparison {
    Equal { negate: bool },
    Order(Ty),
}

enum BTreeInsert {
    ReturnOld(Ty),
    ReplaceValue,
    ReplaceEntry,
}

#[derive(Clone, Copy)]
pub(super) struct OptDirectTag {
    pub(super) off: u64,
    pub(super) ty: Type,
    pub(super) none_val: u128,
    pub(super) some_val: u128,
}

pub(super) struct BTreeLayout {
    pub(super) k_ty: Ty,
    pub(super) v_ty: Ty,
    pub(super) k_size: u64,
    pub(super) k_align: u32,
    pub(super) v_size: u64,
    pub(super) v_align: u32,
    pub(super) root_node_off: u64,
    pub(super) root_height_off: u64,
    pub(super) root_tag: Option<OptDirectTag>,
    pub(super) length_off: u64,
    pub(super) leaf_size: u64,
    pub(super) leaf_align: u32,
    pub(super) internal_size: u64,
    pub(super) internal_align: u32,
    pub(super) parent_off: u64,
    pub(super) parent_tag: Option<OptDirectTag>,
    pub(super) parent_idx_off: u64,
    pub(super) node_len_off: u64,
    pub(super) keys_off: u64,
    pub(super) vals_off: u64,
    pub(super) edges_off: u64,
}

pub(super) struct BTreeRangeLayout {
    pub(super) bt: BTreeLayout,
    pub(super) front_node_off: u64,
    pub(super) front_height_off: u64,
    pub(super) front_idx_off: u64,
    pub(super) front_tag: Option<OptDirectTag>,
    pub(super) back_node_off: u64,
    pub(super) back_height_off: u64,
    pub(super) back_idx_off: u64,
    pub(super) back_tag: Option<OptDirectTag>,
    pub(super) is_set: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum BTreeIterKind {
    MapRef,
    MapMut,
    Keys,
    Values,
    ValuesMut,
    SetRef,
    MapInto,
    IntoKeys,
    IntoValues,
    SetInto,
}

pub(super) struct BTreeIterLayout {
    pub(super) bt: BTreeLayout,
    pub(super) length_off: u64,
    pub(super) front_opt_off: u64,
    pub(super) front_opt_ty: Ty,
    pub(super) back_opt_off: u64,
    pub(super) back_opt_ty: Ty,
    pub(super) opt_some_v: u32,
    pub(super) opt_none_v: u32,
    pub(super) lazy_ty: Ty,
    pub(super) lazy_root_v: u32,
    pub(super) lazy_edge_v: u32,
    pub(super) root_ty: Ty,
    pub(super) root_node_off: u64,
    pub(super) root_height_off: u64,
    pub(super) edge_ty: Ty,
    pub(super) edge_node_off: u64,
    pub(super) edge_height_off: u64,
    pub(super) edge_idx_off: u64,
    pub(super) kind: BTreeIterKind,
}

pub(super) struct BTreeUnionLayout {
    inner: Ty,
    iter_ty: Ty,
    peeked: Ty,
    left: u64,
    right: u64,
    pub(super) iter: BTreeIterLayout,
}

pub(super) struct BTreeSearchLayout {
    difference: bool,
    inner_off: u64,
    inner_ty: Ty,
    search: u32,
    iter_ty: Ty,
    set_ref_ty: Ty,
    map_off: u64,
    pub(super) iter: BTreeIterLayout,
    bt: BTreeLayout,
}

pub(super) struct BTreeEntryLayout {
    pub(super) bt: BTreeLayout,
    pub(super) vac_v: u32,
    pub(super) occ_v: u32,
    pub(super) vac_ty: Ty,
    pub(super) vac_key_off: u64,
    pub(super) vac_handle_off: u64,
    pub(super) vac_handle_ty: Ty,
    pub(super) vac_opt_some_v: u32,
    pub(super) vac_opt_none_v: u32,
    pub(super) vac_inner_handle_ty: Ty,
    pub(super) vac_node_off: u64,
    pub(super) vac_height_off: u64,
    pub(super) vac_idx_off: u64,
    pub(super) vac_map_off: u64,
    occupied: BTreeOccupiedLayout,
}

struct BTreeOccupiedLayout {
    ty: Ty,
    node: u64,
    height: u64,
    idx: u64,
    map: u64,
}

#[derive(Clone, Copy)]
struct BTreeBound {
    unbounded: Value,
    excluded: Value,
    payload: Place,
    ty: Ty,
}

enum BoundSpec {
    Dynamic(BTreeBound),
    Unbounded,
    Included(V, Ty),
    Excluded(V, Ty),
}

impl<'a> Lower<'a> {
    fn option_some_payload(&mut self, opt_ty: Ty) -> R<Option<(u64, Ty, Option<OptDirectTag>)>> {
        if self.world.tys.kind(opt_ty) != K::Adt {
            return Ok(None);
        }
        let def = self.world.tys.a(opt_ty);
        if self.world.prelude_def("Option", true) != Some(def) {
            return Ok(None);
        }
        let Some(some_v) = self.adt_variant_by_name(def, "Some") else {
            return Ok(None);
        };
        let Some(none_v) = self.adt_variant_by_name(def, "None") else {
            return Ok(None);
        };
        let Some(some_idx) = self.world.def_variants[def as usize]
            .iter()
            .position(|&v| v == some_v)
            .map(|i| i as u32)
        else {
            return Ok(None);
        };
        let opt_lay = self.lay(opt_ty)?;
        let direct_tag = match opt_lay.tag {
            Some((_, _, Encoding::Niche { untagged, start, .. })) => {
                if untagged != some_idx || start != 0 {
                    return Ok(None);
                }
                None
            }
            Some((tag_sc, tag_off, Encoding::Direct)) => {
                let tag_ty = super::ir_scalar(tag_sc);
                let none_discr = self.world.def_discr[none_v as usize];
                let some_discr = self.world.def_discr[some_v as usize];
                Some(OptDirectTag {
                    off: tag_off,
                    ty: tag_ty,
                    none_val: none_discr & tag_ty.mask(),
                    some_val: some_discr & tag_ty.mask(),
                })
            }
            _ => return Ok(None),
        };
        let (vlay, ftys) = self.field_layout(opt_ty, some_v)?;
        if ftys.len() != 1 {
            return Ok(None);
        }
        Ok(Some((vlay.offsets[0], ftys[0], direct_tag)))
    }

    fn shift_opt_tag(tag: Option<OptDirectTag>, base_off: u64) -> Option<OptDirectTag> {
        tag.map(|mut t| {
            t.off += base_off;
            t
        })
    }

    fn btree_store_opt_tag(&mut self, base: Value, tag: Option<OptDirectTag>, is_some: bool) {
        if let Some(t) = tag {
            let v = self.b.iconst(t.ty, if is_some { t.some_val } else { t.none_val });
            self.b.store(MemFlags::aligned(t.ty.bytes()), v, base, t.off as i32);
        }
    }

    fn btree_node_layout(&mut self, k_ty: Ty, v_ty: Ty) -> R<Option<BTreeLayout>> {
        if matches!(self.world.tys.kind(k_ty), K::Slice | K::Str | K::Dyn)
            || matches!(self.world.tys.kind(v_ty), K::Slice | K::Str | K::Dyn)
        {
            return Ok(None);
        }
        let k_lay = self.lay(k_ty)?;
        let v_lay = self.lay(v_ty)?;
        let k_size = k_lay.size;
        let k_align = k_lay.align.max(1);
        let v_size = v_lay.size;
        let v_align = v_lay.align.max(1);
        let fields: [(u64, u32); 5] = [(8, 8), (2, 2), (2, 2), (k_size * BTREE_CAP, k_align), (v_size * BTREE_CAP, v_align)];
        let mut order: [usize; 5] = [0, 1, 2, 3, 4];
        order.sort_by_key(|&i| std::cmp::Reverse(fields[i].1));
        let mut offsets = [0u64; 5];
        let mut off = 0u64;
        let mut leaf_align = 1u32;
        for i in order {
            let (sz, al) = fields[i];
            let a64 = al as u64;
            off = off.div_ceil(a64) * a64;
            offsets[i] = off;
            off += sz;
            leaf_align = leaf_align.max(al);
        }
        let la64 = leaf_align as u64;
        let leaf_size = off.div_ceil(la64) * la64;
        let edges_off = leaf_size.div_ceil(8) * 8;
        let internal_align = leaf_align.max(8);
        let ia64 = internal_align as u64;
        let internal_size = (edges_off + 8 * (2 * BTREE_B)).div_ceil(ia64) * ia64;
        Ok(Some(BTreeLayout {
            k_ty,
            v_ty,
            k_size,
            k_align,
            v_size,
            v_align,
            root_node_off: 0,
            root_height_off: 0,
            root_tag: None,
            length_off: 0,
            leaf_size,
            leaf_align,
            internal_size,
            internal_align,
            parent_off: offsets[0],
            parent_tag: None,
            parent_idx_off: offsets[1],
            node_len_off: offsets[2],
            keys_off: offsets[3],
            vals_off: offsets[4],
            edges_off,
        }))
    }

    pub(super) fn btree_map_layout(&mut self, ty: Ty) -> R<Option<BTreeLayout>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "alloc::collections::btree::map::BTreeMap" {
            return Ok(None);
        }
        let args = self.world.tys.args_of(ty).to_vec();
        if args.len() < 2 {
            return Ok(None);
        }
        let k_ty = args[0];
        let v_ty = args[1];
        if let Some(&alloc_ty) = args.get(2)
            && self.lay(alloc_ty)?.size != 0
        {
            return Ok(None);
        }
        let Some((root_off, opt_root_ty)) = self.field_offset_by_name(ty, "root")? else {
            return Ok(None);
        };
        let Some((length_off, _)) = self.field_offset_by_name(ty, "length")? else {
            return Ok(None);
        };
        let Some((some_off, root_ty, root_raw_tag)) = self.option_some_payload(opt_root_ty)? else {
            return Ok(None);
        };
        let Some((node_off, _)) = self.field_offset_by_name(root_ty, "node")? else {
            return Ok(None);
        };
        let Some((height_off, _)) = self.field_offset_by_name(root_ty, "height")? else {
            return Ok(None);
        };
        let Some(mut bt) = self.btree_node_layout(k_ty, v_ty)? else {
            return Ok(None);
        };
        bt.root_node_off = root_off + some_off + node_off;
        bt.root_height_off = root_off + some_off + height_off;
        bt.root_tag = Self::shift_opt_tag(root_raw_tag, root_off);
        bt.length_off = length_off;
        Ok(Some(bt))
    }

    pub(super) fn btree_set_layout(&mut self, ty: Ty) -> R<Option<(u64, Ty, BTreeLayout)>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        if self.world.path_small(adt) != "alloc::collections::btree::set::BTreeSet" {
            return Ok(None);
        }
        let Some((map_off, map_ty)) = self.field_offset_by_name(ty, "map")? else {
            return Ok(None);
        };
        let Some(bt) = self.btree_map_layout(map_ty)? else {
            return Ok(None);
        };
        Ok(Some((map_off, map_ty, bt)))
    }

    pub(super) fn btree_entry_layout(&mut self, ty: Ty) -> R<Option<BTreeEntryLayout>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let def = self.world.tys.a(ty);
        if self.world.path_small(def) != "alloc::collections::btree::map::entry::Entry" {
            return Ok(None);
        }
        self.world.load_adt(def);
        let Some(vac_v) = self.adt_variant_by_name(def, "Vacant") else {
            return Ok(None);
        };
        let Some(occ_v) = self.adt_variant_by_name(def, "Occupied") else {
            return Ok(None);
        };
        let (_, v_ftys) = self.field_layout(ty, vac_v)?;
        let (_, o_ftys) = self.field_layout(ty, occ_v)?;
        if v_ftys.len() != 1 || o_ftys.len() != 1 {
            return Ok(None);
        }
        let vac_ty = v_ftys[0];
        let occ_ty = o_ftys[0];
        let Some((vac_key_off, _)) = self.field_offset_by_name(vac_ty, "key")? else {
            return Ok(None);
        };
        let Some((vac_handle_off, vac_handle_ty)) = self.field_offset_by_name(vac_ty, "handle")? else {
            return Ok(None);
        };
        let Some((vac_map_off, _)) = self.field_offset_by_name(vac_ty, "dormant_map")? else {
            return Ok(None);
        };
        if self.world.tys.kind(vac_handle_ty) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(vac_handle_ty)) {
            return Ok(None);
        }
        let opt_def = self.world.tys.a(vac_handle_ty);
        let Some(vac_opt_some_v) = self.adt_variant_by_name(opt_def, "Some") else {
            return Ok(None);
        };
        let Some(vac_opt_none_v) = self.adt_variant_by_name(opt_def, "None") else {
            return Ok(None);
        };
        let vac_inner_handle_ty = self.world.tys.arg(vac_handle_ty, 0);
        let Some((vh_node_rel, vh_node_ty)) = self.field_offset_by_name(vac_inner_handle_ty, "node")? else {
            return Ok(None);
        };
        let Some((vh_idx_off, _)) = self.field_offset_by_name(vac_inner_handle_ty, "idx")? else {
            return Ok(None);
        };
        let Some((vn_ptr_rel, _)) = self.field_offset_by_name(vh_node_ty, "node")? else {
            return Ok(None);
        };
        let Some((vn_h_rel, _)) = self.field_offset_by_name(vh_node_ty, "height")? else {
            return Ok(None);
        };

        let Some((bt, occupied)) = self.btree_occupied_entry_layout(occ_ty)? else {
            return Ok(None);
        };
        Ok(Some(BTreeEntryLayout {
            bt,
            vac_v,
            occ_v,
            vac_ty,
            vac_key_off,
            vac_handle_off,
            vac_handle_ty,
            vac_opt_some_v,
            vac_opt_none_v,
            vac_inner_handle_ty,
            vac_node_off: vh_node_rel + vn_ptr_rel,
            vac_height_off: vh_node_rel + vn_h_rel,
            vac_idx_off: vh_idx_off,
            vac_map_off,
            occupied,
        }))
    }

    fn btree_occupied_entry_layout(&mut self, ty: Ty) -> R<Option<(BTreeLayout, BTreeOccupiedLayout)>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let def = self.world.tys.a(ty);
        if self.world.path_small(def) != "alloc::collections::btree::map::entry::OccupiedEntry" {
            return Ok(None);
        }
        self.world.load_adt(def);
        let Some((oh_rel, oh_ty)) = self.field_offset_by_name(ty, "handle")? else {
            return Ok(None);
        };
        let Some((map, dormant_ty)) = self.field_offset_by_name(ty, "dormant_map")? else {
            return Ok(None);
        };
        let Some(map_ty) = self
            .world
            .tys
            .args_of(dormant_ty)
            .iter()
            .copied()
            .find(|&a| self.world.tys.kind(a) != K::Region)
        else {
            return Ok(None);
        };
        let Some(bt) = self.btree_map_layout(map_ty)? else {
            return Ok(None);
        };
        let Some((on_rel, on_ty)) = self.field_offset_by_name(oh_ty, "node")? else {
            return Ok(None);
        };
        let Some((oi_rel, _)) = self.field_offset_by_name(oh_ty, "idx")? else {
            return Ok(None);
        };
        let Some((on_ptr_rel, _)) = self.field_offset_by_name(on_ty, "node")? else {
            return Ok(None);
        };
        let Some((height, _)) = self.field_offset_by_name(on_ty, "height")? else {
            return Ok(None);
        };
        let occupied = BTreeOccupiedLayout {
            ty,
            node: oh_rel + on_rel + on_ptr_rel,
            height: oh_rel + on_rel + height,
            idx: oh_rel + oi_rel,
            map,
        };
        Ok(Some((bt, occupied)))
    }

    fn btree_occupied(&mut self, layout: &BTreeOccupiedLayout, map: Value, node: Value, height: Value, idx: Value) -> R<V> {
        let lay = self.lay(layout.ty)?;
        let slot = self.slot(lay.size, lay.align)?;
        self.b.store(MemFlags::aligned(8), node, slot, layout.node as i32);
        self.b.store(MemFlags::aligned(8), height, slot, layout.height as i32);
        self.b.store(MemFlags::aligned(8), idx, slot, layout.idx as i32);
        self.b.store(MemFlags::aligned(8), map, slot, layout.map as i32);
        self.canonical_owned(slot, layout.ty)
    }

    pub(super) fn btree_vacant_entry_layout(&mut self, ty: Ty) -> R<Option<(BTreeLayout, u64, u64)>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let def = self.world.tys.a(ty);
        if self.world.path_small(def) != "alloc::collections::btree::map::entry::VacantEntry" {
            return Ok(None);
        }
        self.world.load_adt(def);
        let Some((vac_key_off, _)) = self.field_offset_by_name(ty, "key")? else {
            return Ok(None);
        };
        let Some((vac_map_off, dormant_ty)) = self.field_offset_by_name(ty, "dormant_map")? else {
            return Ok(None);
        };
        let Some(map_ty) = self
            .world
            .tys
            .args_of(dormant_ty)
            .iter()
            .copied()
            .find(|&a| self.world.tys.kind(a) != K::Region)
        else {
            return Ok(None);
        };
        let Some(bt) = self.btree_map_layout(map_ty)? else {
            return Ok(None);
        };
        Ok(Some((bt, vac_key_off, vac_map_off)))
    }

    pub(super) fn btree_iter_item_ty(&mut self, il: &BTreeIterLayout) -> Ty {
        match il.kind {
            BTreeIterKind::MapRef => {
                let kr = self.world.tys.reference(il.bt.k_ty, false);
                let vr = self.world.tys.reference(il.bt.v_ty, false);
                self.world.tys.tuple(&[kr, vr])
            }
            BTreeIterKind::MapMut => {
                let kr = self.world.tys.reference(il.bt.k_ty, false);
                let vr = self.world.tys.reference(il.bt.v_ty, true);
                self.world.tys.tuple(&[kr, vr])
            }
            BTreeIterKind::Keys | BTreeIterKind::SetRef => self.world.tys.reference(il.bt.k_ty, false),
            BTreeIterKind::Values => self.world.tys.reference(il.bt.v_ty, false),
            BTreeIterKind::ValuesMut => self.world.tys.reference(il.bt.v_ty, true),
            BTreeIterKind::MapInto => self.world.tys.tuple(&[il.bt.k_ty, il.bt.v_ty]),
            BTreeIterKind::IntoKeys => il.bt.k_ty,
            BTreeIterKind::IntoValues => il.bt.v_ty,
            BTreeIterKind::SetInto => il.bt.k_ty,
        }
    }

    pub(super) fn btree_union_layout(&mut self, ty: Ty) -> R<Option<BTreeUnionLayout>> {
        if self.world.tys.kind(ty) != K::Adt || !self.world.path_eq(self.world.tys.a(ty), "alloc::collections::btree::set::Union") {
            return Ok(None);
        }
        let (outer, fields) = self.field_layout(ty, NONE)?;
        let &[inner] = &*fields else { return Ok(None) };
        let (layout, fields) = self.field_layout(inner, NONE)?;
        let &[iter_ty, right_ty, peeked] = &*fields else { return Ok(None) };
        let Some(iter) = self.btree_iter_layout(iter_ty)? else {
            return Ok(None);
        };
        if iter.kind != BTreeIterKind::SetRef || iter_ty != right_ty || !self.is_option_ty(peeked) {
            return Ok(None);
        }
        Ok(Some(BTreeUnionLayout {
            inner,
            iter_ty,
            peeked,
            left: outer.offsets[0] + layout.offsets[0],
            right: outer.offsets[0] + layout.offsets[1],
            iter,
        }))
    }

    pub(super) fn emit_btree_union_next(&mut self, addr: Value, layout: &BTreeUnionLayout, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let item = self.btree_iter_item_ty(&layout.iter);
        if !self.is_option_ty(ret_ty) || self.world.tys.args_of(ret_ty) != [item] {
            return Ok(None);
        }
        let Some(some) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "Some") else {
            return Ok(None);
        };
        let left = self.ptr_add(addr, layout.left);
        let right = self.ptr_add(addr, layout.right);
        let iter = self.lay(layout.iter_ty)?;
        let size = self.b.iconst(Type::I64, iter.size as u128);
        let a = self.slot(iter.size, iter.align)?;
        let b = self.slot(iter.size, iter.align)?;
        self.b.memcpy(a, left, size);
        self.b.memcpy(b, right, size);
        let x = self
            .emit_btree_iter_step(a, &layout.iter, false, ret_ty, expr)?
            .ok_or(Error::Unsupported("union left iterator", expr))?;
        let y = self
            .emit_btree_iter_step(b, &layout.iter, false, ret_ty, expr)?
            .ok_or(Error::Unsupported("union right iterator", expr))?;
        let xp = self.spill(x, ret_ty)?;
        let yp = self.spill(y, ret_ty)?;
        let has_x = self
            .variant_test(xp, ret_ty, some)?
            .ok_or(Error::Unsupported("union left item", expr))?;
        let has_y = self
            .variant_test(yp, ret_ty, some)?
            .ok_or(Error::Unsupported("union right item", expr))?;
        let both = self.b.binary(BinaryOp::Band, has_x, has_y);
        let compare = self.b.create_block();
        let single = self.b.create_block();
        let done = self.b.create_block();
        let result = self.dest(ret_ty)?.ok_or(Error::Unsupported("union item", expr))?;
        self.b.brif(both, compare, &[], single, &[]);
        self.b.switch_to_block(single);
        self.b.memcpy(left, a, size);
        self.b.memcpy(right, b, size);
        let first = self.place_addr(xp, ret_ty, expr)?;
        let second = self.place_addr(yp, ret_ty, expr)?;
        let chosen = self.b.select(has_x, first, second);
        let value = self.read(Place::Mem(chosen, None), ret_ty)?;
        self.store(result, value, ret_ty)?;
        self.b.jump(done, &[]);
        self.b.switch_to_block(compare);
        let kx = self.project_field_any(xp, ret_ty, some, 0, expr)?;
        let ky = self.project_field_any(yp, ret_ty, some, 0, expr)?;
        let xv = self.read(kx, item)?;
        let yv = self.read(ky, item)?;
        let x_addr = self.scalar(xv, item)?;
        let y_addr = self.scalar(yv, item)?;
        let ord = self
            .btree_cmp_key(x_addr, layout.iter.bt.k_ty, yv, item, expr)?
            .ok_or(Error::Unsupported("union key comparison", expr))?;
        let zero = self.b.iconst(Type::I8, 0);
        let take_left = self.b.icmp(IntCC::Sle, ord, zero);
        let take_right = self.b.icmp(IntCC::Sge, ord, zero);
        let update_left = self.b.create_block();
        let check_right = self.b.create_block();
        let update_right = self.b.create_block();
        let chosen = self.b.select(take_left, x_addr, y_addr);
        let value = self.construct(ret_ty, some, &[V::Scalar(chosen)])?;
        self.store(result, value, ret_ty)?;
        self.b.brif(take_left, update_left, &[], check_right, &[]);
        self.b.switch_to_block(update_left);
        self.b.memcpy(left, a, size);
        self.b.jump(check_right, &[]);
        self.b.switch_to_block(check_right);
        self.b.brif(take_right, update_right, &[], done, &[]);
        self.b.switch_to_block(update_right);
        self.b.memcpy(right, b, size);
        self.b.jump(done, &[]);
        self.b.switch_to_block(done);
        self.read(result, ret_ty).map(Some)
    }

    fn emit_btree_set_relation(&mut self, left: Value, right: Value, bt: &BTreeLayout, disjoint: bool, expr: u32) -> R<Option<V>> {
        let Some(iter_def) = self.world.path_def("alloc::collections::btree::set::Iter") else {
            return Ok(None);
        };
        let iter_ty = self.world.tys.adt(iter_def, &[Tys::REGION, bt.k_ty]);
        let Some(iter) = self.btree_iter_layout(iter_ty)? else {
            return Ok(None);
        };
        let Some(opt) = self.world.prelude_def("Option", true) else {
            return Ok(None);
        };
        let Some(some) = self.adt_variant_by_name(opt, "Some") else {
            return Ok(None);
        };
        let item = self.btree_iter_item_ty(&iter);
        let option = self.world.tys.adt(opt, &[item]);
        let Some(value) = self.emit_btree_iter_init(left, bt, iter_ty, expr)? else {
            return Ok(None);
        };
        let place = self.spill(value, iter_ty)?;
        let ptr = self.place_addr(place, iter_ty, expr)?;
        let step = self.b.create_block();
        let probe = self.b.create_block();
        let done = self.b.create_block();
        self.b.jump(step, &[]);
        self.b.switch_to_block(step);
        let value = self
            .emit_btree_iter_step(ptr, &iter, false, option, expr)?
            .ok_or(Error::Unsupported("subset iterator", expr))?;
        let place = self.spill(value, option)?;
        let present = self
            .variant_test(place, option, some)?
            .ok_or(Error::Unsupported("subset option", expr))?;
        self.b.brif(present, probe, &[], done, &[]);
        self.b.switch_to_block(probe);
        let field = self.project_field_any(place, option, some, 0, expr)?;
        let key = self.read(field, item)?;
        let (found, _, _, _) = self
            .emit_btree_find(right, bt, key, item, expr)?
            .ok_or(Error::Unsupported("subset lookup", expr))?;
        if disjoint {
            self.b.brif(found, done, &[], step, &[]);
        } else {
            self.b.brif(found, step, &[], done, &[]);
        }
        self.b.switch_to_block(done);
        let zero = self.b.iconst(Type::I8, 0);
        Ok(Some(V::Scalar(self.b.icmp(IntCC::Eq, present, zero))))
    }

    pub(super) fn btree_search_layout(&mut self, ty: Ty) -> R<Option<BTreeSearchLayout>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let difference = match self.world.path_small(self.world.tys.a(ty)).as_str() {
            "alloc::collections::btree::set::Intersection" => false,
            "alloc::collections::btree::set::Difference" => true,
            _ => return Ok(None),
        };
        let Some((inner_off, inner_ty)) = self.field_offset_by_name(ty, "inner")? else {
            return Ok(None);
        };
        if self.world.tys.kind(inner_ty) != K::Adt {
            return Ok(None);
        }
        let def = self.world.tys.a(inner_ty);
        self.world.load_adt(def);
        let Some(search) = self.adt_variant_by_name(def, "Search") else {
            return Ok(None);
        };
        let (_, fields) = self.field_layout(inner_ty, search)?;
        let &[iter_ty, set_ref_ty] = &*fields else {
            return Ok(None);
        };
        let Some(iter) = self.btree_iter_layout(iter_ty)? else {
            return Ok(None);
        };
        if iter.kind != BTreeIterKind::SetRef || self.world.tys.kind(set_ref_ty) != K::Ref {
            return Ok(None);
        }
        let Some((map_off, _, bt)) = self.btree_set_layout(self.world.tys.inner(set_ref_ty))? else {
            return Ok(None);
        };
        if iter.bt.k_ty != bt.k_ty || !self.btree_can_cmp_key(bt.k_ty, bt.k_ty)? {
            return Ok(None);
        }
        Ok(Some(BTreeSearchLayout {
            difference,
            inner_off,
            inner_ty,
            search,
            iter_ty,
            set_ref_ty,
            map_off,
            iter,
            bt,
        }))
    }

    pub(super) fn emit_btree_search_next(&mut self, addr: Value, layout: &BTreeSearchLayout, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let item_ty = self.btree_iter_item_ty(&layout.iter);
        if self.world.tys.kind(ret_ty) != K::Adt
            || self.world.prelude_def("Option", true) != Some(self.world.tys.a(ret_ty))
            || self.world.tys.args_of(ret_ty) != [item_ty]
        {
            return Ok(None);
        }
        let Some(some) = self.adt_variant_by_name(self.world.tys.a(ret_ty), "Some") else {
            return Ok(None);
        };
        let inner = Place::Mem(self.ptr_add(addr, layout.inner_off), None);
        let Some(is_search) = self.variant_test(inner, layout.inner_ty, layout.search)? else {
            return Ok(None);
        };
        let valid = self.b.create_block();
        let invalid = self.b.create_block();
        self.b.brif(is_search, valid, &[], invalid, &[]);
        self.b.switch_to_block(invalid);
        self.b.trap();
        self.b.switch_to_block(valid);
        let iter = self.project_field_any(inner, layout.inner_ty, layout.search, 0, expr)?;
        let iter_ptr = self.place_addr(iter, layout.iter_ty, expr)?;
        let set = self.project_field_any(inner, layout.inner_ty, layout.search, 1, expr)?;
        let set_val = self.read(set, layout.set_ref_ty)?;
        let set_ptr = self.scalar(set_val, layout.set_ref_ty)?;
        let map_ptr = self.ptr_add(set_ptr, layout.map_off);
        let step = self.b.create_block();
        let probe = self.b.create_block();
        let done = self.b.create_block();
        self.b.jump(step, &[]);
        self.b.switch_to_block(step);
        let next = self
            .emit_btree_iter_step(iter_ptr, &layout.iter, false, ret_ty, expr)?
            .ok_or(Error::Unsupported("set search iterator", expr))?;
        let option = self.spill(next, ret_ty)?;
        let present = self
            .variant_test(option, ret_ty, some)?
            .ok_or(Error::Unsupported("Option::Some", expr))?;
        self.b.brif(present, probe, &[], done, &[]);
        self.b.switch_to_block(probe);
        let key = self.project_field_any(option, ret_ty, some, 0, expr)?;
        let key_ref = self.read(key, item_ty)?;
        let (found, _, _, _) = self
            .emit_btree_find(map_ptr, &layout.bt, key_ref, item_ty, expr)?
            .ok_or(Error::Unsupported("set search lookup", expr))?;
        if layout.difference {
            self.b.brif(found, step, &[], done, &[]);
        } else {
            self.b.brif(found, done, &[], step, &[]);
        }
        self.b.switch_to_block(done);
        self.read(option, ret_ty).map(Some)
    }

    pub(super) fn btree_iter_layout(&mut self, ty: Ty) -> R<Option<BTreeIterLayout>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let def = self.world.tys.a(ty);
        let p = self.world.path_small(def);
        let (core_ty, base_off, kind) = match p.as_str() {
            "alloc::collections::btree::map::Iter" => (ty, 0u64, BTreeIterKind::MapRef),
            "alloc::collections::btree::map::IterMut" => (ty, 0u64, BTreeIterKind::MapMut),
            "alloc::collections::btree::map::IntoIter" => (ty, 0u64, BTreeIterKind::MapInto),
            "alloc::collections::btree::map::Keys" => {
                let Some((off, inner)) = self.field_offset_by_name(ty, "inner")? else {
                    return Ok(None);
                };
                (inner, off, BTreeIterKind::Keys)
            }
            "alloc::collections::btree::map::Values" => {
                let Some((off, inner)) = self.field_offset_by_name(ty, "inner")? else {
                    return Ok(None);
                };
                (inner, off, BTreeIterKind::Values)
            }
            "alloc::collections::btree::map::ValuesMut" => {
                let Some((off, inner)) = self.field_offset_by_name(ty, "inner")? else {
                    return Ok(None);
                };
                (inner, off, BTreeIterKind::ValuesMut)
            }
            "alloc::collections::btree::map::IntoKeys" => {
                let Some((off, inner)) = self.field_offset_by_name(ty, "inner")? else {
                    return Ok(None);
                };
                (inner, off, BTreeIterKind::IntoKeys)
            }
            "alloc::collections::btree::map::IntoValues" => {
                let Some((off, inner)) = self.field_offset_by_name(ty, "inner")? else {
                    return Ok(None);
                };
                (inner, off, BTreeIterKind::IntoValues)
            }
            "alloc::collections::btree::set::Iter" => {
                let Some((o1, keys_ty)) = self.field_offset_by_name(ty, "iter")? else {
                    return Ok(None);
                };
                let Some((o2, inner)) = self.field_offset_by_name(keys_ty, "inner")? else {
                    return Ok(None);
                };
                (inner, o1 + o2, BTreeIterKind::SetRef)
            }
            "alloc::collections::btree::set::IntoIter" => {
                let Some((off, inner)) = self.field_offset_by_name(ty, "iter")? else {
                    return Ok(None);
                };
                (inner, off, BTreeIterKind::SetInto)
            }
            _ => return Ok(None),
        };
        let args = self.world.tys.args_of(core_ty).to_vec();
        let non_reg: Vec<Ty> = args.iter().copied().filter(|&a| self.world.tys.kind(a) != K::Region).collect();
        if non_reg.len() < 2 {
            return Ok(None);
        }
        let (k_ty, v_ty) = (non_reg[0], non_reg[1]);
        let Some((range_rel, range_ty)) = self.field_offset_by_name(core_ty, "range")? else {
            return Ok(None);
        };
        let Some((length_rel, _)) = self.field_offset_by_name(core_ty, "length")? else {
            return Ok(None);
        };
        let range_off = base_off + range_rel;
        let length_off = base_off + length_rel;
        let Some((f_rel, front_opt_ty)) = self.field_offset_by_name(range_ty, "front")? else {
            return Ok(None);
        };
        let Some((b_rel, back_opt_ty)) = self.field_offset_by_name(range_ty, "back")? else {
            return Ok(None);
        };
        if self.world.tys.kind(front_opt_ty) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(front_opt_ty)) {
            return Ok(None);
        }
        let opt_def = self.world.tys.a(front_opt_ty);
        let Some(opt_some_v) = self.adt_variant_by_name(opt_def, "Some") else {
            return Ok(None);
        };
        let Some(opt_none_v) = self.adt_variant_by_name(opt_def, "None") else {
            return Ok(None);
        };
        let lazy_ty = self.world.tys.arg(front_opt_ty, 0);
        if self.world.tys.kind(lazy_ty) != K::Adt {
            return Ok(None);
        }
        let lazy_def = self.world.tys.a(lazy_ty);
        self.world.load_adt(lazy_def);
        let Some(lazy_root_v) = self.adt_variant_by_name(lazy_def, "Root") else {
            return Ok(None);
        };
        let Some(lazy_edge_v) = self.adt_variant_by_name(lazy_def, "Edge") else {
            return Ok(None);
        };
        let (_, root_ftys) = self.field_layout(lazy_ty, lazy_root_v)?;
        let (_, edge_ftys) = self.field_layout(lazy_ty, lazy_edge_v)?;
        if root_ftys.len() != 1 || edge_ftys.len() != 1 {
            return Ok(None);
        }
        let root_ty = root_ftys[0];
        let edge_ty = edge_ftys[0];
        let Some((root_node_off, _)) = self.field_offset_by_name(root_ty, "node")? else {
            return Ok(None);
        };
        let Some((root_height_off, _)) = self.field_offset_by_name(root_ty, "height")? else {
            return Ok(None);
        };
        let Some((en_rel, en_ty)) = self.field_offset_by_name(edge_ty, "node")? else {
            return Ok(None);
        };
        let Some((edge_idx_off, _)) = self.field_offset_by_name(edge_ty, "idx")? else {
            return Ok(None);
        };
        let Some((enn_off, _)) = self.field_offset_by_name(en_ty, "node")? else {
            return Ok(None);
        };
        let Some((enh_off, _)) = self.field_offset_by_name(en_ty, "height")? else {
            return Ok(None);
        };
        let Some(bt) = self.btree_node_layout(k_ty, v_ty)? else {
            return Ok(None);
        };
        Ok(Some(BTreeIterLayout {
            bt,
            length_off,
            front_opt_off: range_off + f_rel,
            front_opt_ty,
            back_opt_off: range_off + b_rel,
            back_opt_ty,
            opt_some_v,
            opt_none_v,
            lazy_ty,
            lazy_root_v,
            lazy_edge_v,
            root_ty,
            root_node_off,
            root_height_off,
            edge_ty,
            edge_node_off: en_rel + enn_off,
            edge_height_off: en_rel + enh_off,
            edge_idx_off,
            kind,
        }))
    }

    pub(super) fn btree_range_layout(&mut self, ty: Ty) -> R<Option<BTreeRangeLayout>> {
        if self.world.tys.kind(ty) != K::Adt {
            return Ok(None);
        }
        let adt = self.world.tys.a(ty);
        let path = self.world.path_small(adt);
        let (core_ty, base_off, is_set) = match path.as_str() {
            "alloc::collections::btree::map::Range" | "alloc::collections::btree::map::RangeMut" => (ty, 0u64, false),
            "alloc::collections::btree::set::Range" => {
                let Some((off, map_range_ty)) = self.field_offset_by_name(ty, "iter")? else {
                    return Ok(None);
                };
                (map_range_ty, off, true)
            }
            _ => return Ok(None),
        };
        let args = self.world.tys.args_of(core_ty).to_vec();
        if args.len() < 2 {
            return Ok(None);
        }
        let (k_ty, v_ty) = if args.len() >= 3 && self.world.tys.kind(args[0]) == K::Region {
            (args[1], args[2])
        } else {
            (args[0], args[1])
        };
        let Some((inner_rel, leaf_range_ty)) = self.field_offset_by_name(core_ty, "inner")? else {
            return Ok(None);
        };
        let inner_off = base_off + inner_rel;
        let Some((front_off, opt_front_ty)) = self.field_offset_by_name(leaf_range_ty, "front")? else {
            return Ok(None);
        };
        let Some((back_off, opt_back_ty)) = self.field_offset_by_name(leaf_range_ty, "back")? else {
            return Ok(None);
        };
        let Some((front_some_off, front_handle_ty, front_raw_tag)) = self.option_some_payload(opt_front_ty)? else {
            return Ok(None);
        };
        let Some((back_some_off, back_handle_ty, back_raw_tag)) = self.option_some_payload(opt_back_ty)? else {
            return Ok(None);
        };
        let Some((fh_node_off, fh_noderef_ty)) = self.field_offset_by_name(front_handle_ty, "node")? else {
            return Ok(None);
        };
        let Some((fh_idx_off, _)) = self.field_offset_by_name(front_handle_ty, "idx")? else {
            return Ok(None);
        };
        let Some((fnr_node_off, _)) = self.field_offset_by_name(fh_noderef_ty, "node")? else {
            return Ok(None);
        };
        let Some((fnr_height_off, _)) = self.field_offset_by_name(fh_noderef_ty, "height")? else {
            return Ok(None);
        };
        let Some((bh_node_off, bh_noderef_ty)) = self.field_offset_by_name(back_handle_ty, "node")? else {
            return Ok(None);
        };
        let Some((bh_idx_off, _)) = self.field_offset_by_name(back_handle_ty, "idx")? else {
            return Ok(None);
        };
        let Some((bnr_node_off, _)) = self.field_offset_by_name(bh_noderef_ty, "node")? else {
            return Ok(None);
        };
        let Some((bnr_height_off, _)) = self.field_offset_by_name(bh_noderef_ty, "height")? else {
            return Ok(None);
        };
        let Some(bt) = self.btree_node_layout(k_ty, v_ty)? else {
            return Ok(None);
        };
        Ok(Some(BTreeRangeLayout {
            bt,
            front_node_off: inner_off + front_off + front_some_off + fh_node_off + fnr_node_off,
            front_height_off: inner_off + front_off + front_some_off + fh_node_off + fnr_height_off,
            front_idx_off: inner_off + front_off + front_some_off + fh_idx_off,
            front_tag: Self::shift_opt_tag(front_raw_tag, inner_off + front_off),
            back_node_off: inner_off + back_off + back_some_off + bh_node_off + bnr_node_off,
            back_height_off: inner_off + back_off + back_some_off + bh_node_off + bnr_height_off,
            back_idx_off: inner_off + back_off + back_some_off + bh_idx_off,
            back_tag: Self::shift_opt_tag(back_raw_tag, inner_off + back_off),
            is_set,
        }))
    }

    fn btree_elem_ptr(&mut self, node: Value, base_off: u64, elem_size: u64, idx: Value) -> Value {
        let base = self.ptr_add(node, base_off);
        if elem_size == 0 {
            return base;
        }
        let sz = self.b.iconst(Type::I64, elem_size as u128);
        let byte_off = self.b.binary(BinaryOp::Imul, idx, sz);
        let off_ptr = self.b.cast(CastOp::Bitcast, Type::Ptr, byte_off);
        self.b.binary(BinaryOp::Iadd, base, off_ptr)
    }

    fn btree_load_len(&mut self, node: Value, bt: &BTreeLayout) -> Value {
        let len16 = self.b.load(Type::I16, MemFlags::aligned(2), node, bt.node_len_off as i32);
        self.b.cast(CastOp::Zext, Type::I64, len16)
    }

    fn btree_store_len(&mut self, node: Value, len64: Value, bt: &BTreeLayout) {
        let len16 = self.b.cast(CastOp::Trunc, Type::I16, len64);
        self.b.store(MemFlags::aligned(2), len16, node, bt.node_len_off as i32);
    }

    fn btree_load_parent(&mut self, node: Value, bt: &BTreeLayout) -> Value {
        self.b.load(Type::Ptr, MemFlags::aligned(8), node, bt.parent_off as i32)
    }

    fn btree_store_parent(&mut self, node: Value, parent: Value, bt: &BTreeLayout) {
        self.b.store(MemFlags::aligned(8), parent, node, bt.parent_off as i32);
        if let Some(t) = bt.parent_tag {
            let null_p = self.b.iconst(Type::Ptr, 0);
            let is_some = self.b.icmp(IntCC::Ne, parent, null_p);
            let some_v = self.b.iconst(t.ty, t.some_val);
            let none_v = self.b.iconst(t.ty, t.none_val);
            let tv = self.b.select(is_some, some_v, none_v);
            self.b.store(MemFlags::aligned(t.ty.bytes()), tv, node, t.off as i32);
        }
    }

    fn btree_load_parent_idx(&mut self, node: Value, bt: &BTreeLayout) -> Value {
        let idx16 = self.b.load(Type::I16, MemFlags::aligned(2), node, bt.parent_idx_off as i32);
        self.b.cast(CastOp::Zext, Type::I64, idx16)
    }

    fn btree_store_parent_idx(&mut self, node: Value, idx64: Value, bt: &BTreeLayout) {
        let idx16 = self.b.cast(CastOp::Trunc, Type::I16, idx64);
        self.b.store(MemFlags::aligned(2), idx16, node, bt.parent_idx_off as i32);
    }

    fn btree_load_edge(&mut self, node: Value, idx: Value, bt: &BTreeLayout) -> Value {
        let ep = self.btree_elem_ptr(node, bt.edges_off, 8, idx);
        self.b.load(Type::Ptr, MemFlags::aligned(8), ep, 0)
    }

    fn btree_store_edge(&mut self, node: Value, idx: Value, child: Value, bt: &BTreeLayout) {
        let ep = self.btree_elem_ptr(node, bt.edges_off, 8, idx);
        self.b.store(MemFlags::aligned(8), child, ep, 0);
    }

    #[allow(clippy::too_many_arguments)]
    fn btree_move_elems(
        &mut self,
        dst_node: Value,
        dst_idx: Value,
        src_node: Value,
        src_idx: Value,
        count: Value,
        base_off: u64,
        elem_size: u64,
    ) {
        if elem_size == 0 {
            return;
        }
        let zero = self.b.iconst(Type::I64, 0);
        let has = self.b.icmp(IntCC::Ugt, count, zero);
        let do_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(has, do_bb, &[], done_bb, &[]);
        self.b.switch_to_block(do_bb);
        let dst = self.btree_elem_ptr(dst_node, base_off, elem_size, dst_idx);
        let src = self.btree_elem_ptr(src_node, base_off, elem_size, src_idx);
        let sz = self.b.iconst(Type::I64, elem_size as u128);
        let bytes = self.b.binary(BinaryOp::Imul, count, sz);
        self.b.memmove(dst, src, bytes);
        self.b.jump(done_bb, &[]);
        self.b.switch_to_block(done_bb);
    }

    fn btree_copy_one(&mut self, dst: Value, src: Value, size: u64) {
        if size == 0 {
            return;
        }
        let sz = self.b.iconst(Type::I64, size as u128);
        self.b.memcpy(dst, src, sz);
    }

    fn btree_fix_children_parents(&mut self, parent: Value, start_idx: Value, end_excl: Value, bt: &BTreeLayout) {
        let j_var = self.b.declare_var(Type::I64);
        self.b.def_var(j_var, start_idx);
        let head = self.b.create_block();
        let body = self.b.create_block();
        let done = self.b.create_block();
        self.b.jump(head, &[]);
        self.b.switch_to_block(head);
        let j = self.b.use_var(j_var);
        let more = self.b.icmp(IntCC::Ult, j, end_excl);
        self.b.brif(more, body, &[], done, &[]);
        self.b.switch_to_block(body);
        let child = self.btree_load_edge(parent, j, bt);
        self.btree_store_parent(child, parent, bt);
        self.btree_store_parent_idx(child, j, bt);
        let one = self.b.iconst(Type::I64, 1);
        let nj = self.b.binary(BinaryOp::Iadd, j, one);
        self.b.def_var(j_var, nj);
        self.b.jump(head, &[]);
        self.b.switch_to_block(done);
    }

    fn btree_alloc_node(&mut self, alloc_fn: FuncId, is_internal: bool, bt: &BTreeLayout) -> Value {
        let (sz, al) = if is_internal {
            (bt.internal_size, bt.internal_align)
        } else {
            (bt.leaf_size, bt.leaf_align)
        };
        let sz_v = self.b.iconst(Type::I64, sz.max(1) as u128);
        let al_v = self.b.iconst(Type::I64, al as u128);
        let node = self.b.call(alloc_fn, &[sz_v, al_v], &[Type::Ptr])[0];
        let null_p = self.b.iconst(Type::Ptr, 0);
        let zero64 = self.b.iconst(Type::I64, 0);
        self.btree_store_parent(node, null_p, bt);
        self.btree_store_parent_idx(node, zero64, bt);
        self.btree_store_len(node, zero64, bt);
        node
    }

    fn btree_dealloc_node(&mut self, dealloc_fn: FuncId, node: Value, is_internal: Value, bt: &BTreeLayout) {
        let leaf_sz = self.b.iconst(Type::I64, bt.leaf_size.max(1) as u128);
        let leaf_al = self.b.iconst(Type::I64, bt.leaf_align as u128);
        let int_sz = self.b.iconst(Type::I64, bt.internal_size.max(1) as u128);
        let int_al = self.b.iconst(Type::I64, bt.internal_align as u128);
        let sz = self.b.select(is_internal, int_sz, leaf_sz);
        let al = self.b.select(is_internal, int_al, leaf_al);
        self.b.call(dealloc_fn, &[node, sz, al], &[]);
    }

    pub(super) fn btree_can_cmp_key(&mut self, k_ty: Ty, mut q_ty: Ty) -> R<bool> {
        while self.world.tys.kind(q_ty).is_ref() && self.world.tys.kind(self.world.tys.inner(q_ty)).is_ref() {
            q_ty = self.world.tys.inner(q_ty);
        }
        if self.world.path_def("core::cmp::Ordering").is_none() {
            return Ok(false);
        }
        if !self.world.tys.kind(q_ty).is_ref() {
            return Ok(q_ty == k_ty);
        }
        let q_inner = self.world.tys.inner(q_ty);
        if q_inner == k_ty || (self.world.tys.kind(k_ty).is_ref() && self.world.tys.inner(k_ty) == q_inner) {
            return Ok(true);
        }
        if q_inner == Tys::STR && self.is_rc_arc_str(k_ty) {
            return Ok(true);
        }
        if q_inner == Tys::STR
            && self.world.tys.kind(k_ty) == K::Adt
            && self.world.prelude_def("String", true) == Some(self.world.tys.a(k_ty))
            && self.vec_field_offsets(k_ty)?.is_some()
        {
            return Ok(true);
        }
        if q_inner == Tys::STR
            && self.world.tys.kind(k_ty) == K::Adt
            && self.world.lang_def("owned_box") == Some(self.world.tys.a(k_ty))
            && self.world.tys.args_of(k_ty).first().copied() == Some(Tys::STR)
        {
            return Ok(true);
        }
        if self.world.tys.kind(q_inner) == K::Slice
            && let Some((_, _, _, elem_ty)) = self.vec_field_offsets(k_ty)?
            && elem_ty == self.world.tys.inner(q_inner)
        {
            return Ok(true);
        }
        Ok((self.world.tys.kind(q_inner) == K::Slice
            && self.world.tys.kind(k_ty) == K::Adt
            && self.world.lang_def("owned_box") == Some(self.world.tys.a(k_ty))
            && self.world.tys.args_of(k_ty).first().copied() == Some(q_inner))
            || self.borrow_trait_impl(k_ty, q_inner).is_some())
    }

    fn btree_cmp_key(&mut self, k_ptr: Value, k_ty: Ty, q_val: V, mut q_ty: Ty, expr: u32) -> R<Option<Value>> {
        let mut qv = q_val;
        while self.world.tys.kind(q_ty).is_ref() && self.world.tys.kind(self.world.tys.inner(q_ty)).is_ref() {
            let p = self.scalar(qv, q_ty)?;
            q_ty = self.world.tys.inner(q_ty);
            qv = self.read(Place::Mem(p, None), q_ty)?;
        }
        let Some(ord_def) = self.world.path_def("core::cmp::Ordering") else {
            return Ok(None);
        };
        let ord_ty = self.world.tys.adt(ord_def, &[]);
        if !self.world.tys.kind(q_ty).is_ref() {
            if q_ty == k_ty {
                let q_lay = self.lay(q_ty)?;
                let q_slot = self.slot(q_lay.size.max(1), q_lay.align.max(1))?;
                self.store(Place::Mem(q_slot, None), qv, q_ty)?;
                let ord_v = self.emit_value_cmp(Place::Mem(k_ptr, None), Place::Mem(q_slot, None), k_ty, ord_ty, expr)?;
                return self.scalar(ord_v, ord_ty).map(Some);
            }
            return Ok(None);
        }
        let q_inner = self.world.tys.inner(q_ty);
        if q_inner == k_ty {
            let q_ptr = self.scalar(qv, q_ty)?;
            let ord_v = self.emit_value_cmp(Place::Mem(k_ptr, None), Place::Mem(q_ptr, None), k_ty, ord_ty, expr)?;
            return self.scalar(ord_v, ord_ty).map(Some);
        }
        if self.world.tys.kind(k_ty).is_ref() && self.world.tys.inner(k_ty) == q_inner {
            let kv = self.read(Place::Mem(k_ptr, None), k_ty)?;
            if let Some(ord_v) = self.try_inline_cmp((kv, k_ty), (qv, q_ty), ord_ty, expr)? {
                return self.scalar(ord_v, ord_ty).map(Some);
            }
            if !matches!(self.world.tys.kind(q_inner), K::Slice | K::Str | K::Dyn) {
                let kp = self.scalar(kv, k_ty)?;
                let qp = self.scalar(qv, q_ty)?;
                let ord_v = self.emit_value_cmp(Place::Mem(kp, None), Place::Mem(qp, None), q_inner, ord_ty, expr)?;
                return self.scalar(ord_v, ord_ty).map(Some);
            }
            return Ok(None);
        }
        if q_inner == Tys::STR {
            let key_ref = self.world.tys.reference(k_ty, false);
            let str_ref = self.world.tys.reference(Tys::STR, false);
            if let Some((data, len)) = self.extract_str_ref_bytes(V::Scalar(k_ptr), key_ref)?
                && let Some(ord) = self.try_inline_cmp((V::Pair(data, len), str_ref), (qv, str_ref), ord_ty, expr)?
            {
                return self.scalar(ord, ord_ty).map(Some);
            }
        }
        if self.world.tys.kind(q_inner) == K::Slice
            && let Some((ptr_off, _, len_off, elem_ty)) = self.vec_field_offsets(k_ty)?
            && elem_ty == self.world.tys.inner(q_inner)
        {
            let k_data = self.b.load(Type::Ptr, MemFlags::aligned(8), k_ptr, ptr_off as i32);
            let k_len = self.b.load(Type::I64, MemFlags::aligned(8), k_ptr, len_off as i32);
            let slice_ref = self.world.tys.reference(q_inner, false);
            if let Some(ord_v) = self.try_inline_cmp((V::Pair(k_data, k_len), slice_ref), (qv, slice_ref), ord_ty, expr)? {
                return self.scalar(ord_v, ord_ty).map(Some);
            }
        }
        if self.world.tys.kind(q_inner) == K::Slice
            && self.world.tys.kind(k_ty) == K::Adt
            && self.world.lang_def("owned_box") == Some(self.world.tys.a(k_ty))
            && self.world.tys.args_of(k_ty).first().copied() == Some(q_inner)
        {
            let k_data = self.b.load(Type::Ptr, MemFlags::aligned(8), k_ptr, 0);
            let k_len = self.b.load(Type::I64, MemFlags::aligned(8), k_ptr, 8);
            let slice_ref = self.world.tys.reference(q_inner, false);
            if let Some(ord_v) = self.try_inline_cmp((V::Pair(k_data, k_len), slice_ref), (qv, slice_ref), ord_ty, expr)? {
                return self.scalar(ord_v, ord_ty).map(Some);
            }
        }
        if let Some((method, list)) = self.borrow_trait_impl(k_ty, q_inner) {
            let args = self.world.tys.tuple(&list);
            let abi = self.abi_for(method, args, expr)?;
            let key_ref = self.world.tys.reference(k_ty, false);
            let borrowed = self.call_args(&abi, &[(V::Scalar(k_ptr), key_ref)], q_ty)?;
            let ordering = if let Some(ord) = self.try_inline_cmp((borrowed, q_ty), (qv, q_ty), ord_ty, expr)? {
                ord
            } else {
                let ord = self
                    .world
                    .path_def("core::cmp::Ord")
                    .and_then(|tr| self.world.trait_method(tr, "cmp"))
                    .ok_or(Error::Unsupported("borrowed key ordering", expr))?;
                let args = self.world.tys.tuple(&[q_inner]);
                let abi = self.abi_for(ord, args, expr)?;
                self.call_args(&abi, &[(borrowed, q_ty), (qv, q_ty)], ord_ty)?
            };
            return self.scalar(ordering, ord_ty).map(Some);
        }
        Ok(None)
    }

    pub(super) fn emit_btree_hash(&mut self, map: Value, bt: &BTreeLayout, hasher: Value, hasher_ty: Ty, expr: u32) -> R<bool> {
        let len_addr = self.ptr_add(map, bt.length_off);
        let len_ref = self.world.tys.reference(Tys::USIZE, false);
        if !self.emit_hash_value(V::Scalar(len_addr), len_ref, hasher, hasher_ty, expr)? {
            return Ok(false);
        }
        let len = self.b.load(Type::I64, MemFlags::aligned(8), len_addr, 0);
        let zero = self.b.iconst(Type::I64, 0);
        let empty = self.b.icmp(IntCC::Eq, len, zero);
        let start = self.b.create_block();
        let body = self.b.create_block();
        let done = self.b.create_block();
        let remaining = self.b.append_block_param(body, Type::I64);
        self.b.brif(empty, done, &[], start, &[]);
        self.b.switch_to_block(start);
        let root = self.b.load(Type::Ptr, MemFlags::aligned(8), map, bt.root_node_off as i32);
        let height = self.b.load(Type::I64, MemFlags::aligned(8), map, bt.root_height_off as i32);
        let first = self.btree_first_leaf(root, height, bt);
        let node = self.b.declare_var(Type::Ptr);
        let idx = self.b.declare_var(Type::I64);
        self.b.def_var(node, first);
        self.b.def_var(idx, zero);
        self.b.jump(body, &[len]);
        self.b.switch_to_block(body);
        let (key, val) = self.btree_advance_front(node, idx, bt);
        for (ptr, ty) in [(key, bt.k_ty), (val, bt.v_ty)] {
            let reference = self.world.tys.reference(ty, false);
            if !self.emit_hash_value(V::Scalar(ptr), reference, hasher, hasher_ty, expr)? {
                return unsupported("BTreeMap element hash", expr);
            }
        }
        let one = self.b.iconst(Type::I64, 1);
        let next = self.b.binary(BinaryOp::Isub, remaining, one);
        let more = self.b.icmp(IntCC::Ne, next, zero);
        self.b.brif(more, body, &[next], done, &[]);
        self.b.switch_to_block(done);
        Ok(true)
    }

    fn btree_first_leaf(&mut self, root: Value, height: Value, bt: &BTreeLayout) -> Value {
        let cur_var = self.b.declare_var(Type::Ptr);
        let h_var = self.b.declare_var(Type::I64);
        self.b.def_var(cur_var, root);
        self.b.def_var(h_var, height);
        let head = self.b.create_block();
        let step = self.b.create_block();
        let done = self.b.create_block();
        self.b.jump(head, &[]);
        self.b.switch_to_block(head);
        let h = self.b.use_var(h_var);
        let zero = self.b.iconst(Type::I64, 0);
        let more = self.b.icmp(IntCC::Ugt, h, zero);
        self.b.brif(more, step, &[], done, &[]);
        self.b.switch_to_block(step);
        let cur = self.b.use_var(cur_var);
        let child = self.btree_load_edge(cur, zero, bt);
        let one = self.b.iconst(Type::I64, 1);
        let nh = self.b.binary(BinaryOp::Isub, h, one);
        self.b.def_var(cur_var, child);
        self.b.def_var(h_var, nh);
        self.b.jump(head, &[]);
        self.b.switch_to_block(done);
        self.b.use_var(cur_var)
    }

    fn btree_last_leaf(&mut self, root: Value, height: Value, bt: &BTreeLayout) -> Value {
        let cur_var = self.b.declare_var(Type::Ptr);
        let h_var = self.b.declare_var(Type::I64);
        self.b.def_var(cur_var, root);
        self.b.def_var(h_var, height);
        let head = self.b.create_block();
        let step = self.b.create_block();
        let done = self.b.create_block();
        self.b.jump(head, &[]);
        self.b.switch_to_block(head);
        let h = self.b.use_var(h_var);
        let zero = self.b.iconst(Type::I64, 0);
        let more = self.b.icmp(IntCC::Ugt, h, zero);
        self.b.brif(more, step, &[], done, &[]);
        self.b.switch_to_block(step);
        let cur = self.b.use_var(cur_var);
        let nlen = self.btree_load_len(cur, bt);
        let child = self.btree_load_edge(cur, nlen, bt);
        let one = self.b.iconst(Type::I64, 1);
        let nh = self.b.binary(BinaryOp::Isub, h, one);
        self.b.def_var(cur_var, child);
        self.b.def_var(h_var, nh);
        self.b.jump(head, &[]);
        self.b.switch_to_block(done);
        self.b.use_var(cur_var)
    }

    fn btree_advance_front(&mut self, node_var: Variable, idx_var: Variable, bt: &BTreeLayout) -> (Value, Value) {
        let kv_node_var = self.b.declare_var(Type::Ptr);
        let kv_idx_var = self.b.declare_var(Type::I64);
        let cur = self.b.use_var(node_var);
        let idx = self.b.use_var(idx_var);
        let nlen = self.btree_load_len(cur, bt);
        let in_leaf = self.b.icmp(IntCC::Ult, idx, nlen);
        let zero = self.b.iconst(Type::I64, 0);
        let one = self.b.iconst(Type::I64, 1);
        let leaf_bb = self.b.create_block();
        let ascend_init = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(in_leaf, leaf_bb, &[], ascend_init, &[]);

        self.b.switch_to_block(leaf_bb);
        self.b.def_var(kv_node_var, cur);
        self.b.def_var(kv_idx_var, idx);
        let nidx = self.b.binary(BinaryOp::Iadd, idx, one);
        self.b.def_var(idx_var, nidx);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(ascend_init);
        let asc_cur = self.b.declare_var(Type::Ptr);
        let asc_cnt = self.b.declare_var(Type::I64);
        self.b.def_var(asc_cur, cur);
        self.b.def_var(asc_cnt, zero);
        let asc_loop = self.b.create_block();
        let asc_found = self.b.create_block();
        let asc_next = self.b.create_block();
        self.b.jump(asc_loop, &[]);

        self.b.switch_to_block(asc_loop);
        let ac = self.b.use_var(asc_cur);
        let p = self.btree_load_parent(ac, bt);
        let pi = self.btree_load_parent_idx(ac, bt);
        let cnt = self.b.use_var(asc_cnt);
        let ncnt = self.b.binary(BinaryOp::Iadd, cnt, one);
        self.b.def_var(asc_cnt, ncnt);
        let plen = self.btree_load_len(p, bt);
        let has_right = self.b.icmp(IntCC::Ult, pi, plen);
        self.b.brif(has_right, asc_found, &[], asc_next, &[]);

        self.b.switch_to_block(asc_next);
        self.b.def_var(asc_cur, p);
        self.b.jump(asc_loop, &[]);

        self.b.switch_to_block(asc_found);
        self.b.def_var(kv_node_var, p);
        self.b.def_var(kv_idx_var, pi);
        let pi_plus = self.b.binary(BinaryOp::Iadd, pi, one);
        let right_child = self.btree_load_edge(p, pi_plus, bt);
        let down_steps = self.b.binary(BinaryOp::Isub, ncnt, one);
        let next_leaf = self.btree_first_leaf(right_child, down_steps, bt);
        self.b.def_var(node_var, next_leaf);
        self.b.def_var(idx_var, zero);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        let kn = self.b.use_var(kv_node_var);
        let ki = self.b.use_var(kv_idx_var);
        let kp = self.btree_elem_ptr(kn, bt.keys_off, bt.k_size, ki);
        let vp = self.btree_elem_ptr(kn, bt.vals_off, bt.v_size, ki);
        (kp, vp)
    }

    fn btree_advance_back(&mut self, node_var: Variable, idx_var: Variable, bt: &BTreeLayout) -> (Value, Value) {
        let kv_node_var = self.b.declare_var(Type::Ptr);
        let kv_idx_var = self.b.declare_var(Type::I64);
        let cur = self.b.use_var(node_var);
        let idx = self.b.use_var(idx_var);
        let zero = self.b.iconst(Type::I64, 0);
        let one = self.b.iconst(Type::I64, 1);
        let in_leaf = self.b.icmp(IntCC::Ugt, idx, zero);
        let leaf_bb = self.b.create_block();
        let ascend_init = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(in_leaf, leaf_bb, &[], ascend_init, &[]);

        self.b.switch_to_block(leaf_bb);
        let pidx = self.b.binary(BinaryOp::Isub, idx, one);
        self.b.def_var(kv_node_var, cur);
        self.b.def_var(kv_idx_var, pidx);
        self.b.def_var(idx_var, pidx);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(ascend_init);
        let asc_cur = self.b.declare_var(Type::Ptr);
        let asc_cnt = self.b.declare_var(Type::I64);
        self.b.def_var(asc_cur, cur);
        self.b.def_var(asc_cnt, zero);
        let asc_loop = self.b.create_block();
        let asc_found = self.b.create_block();
        let asc_next = self.b.create_block();
        self.b.jump(asc_loop, &[]);

        self.b.switch_to_block(asc_loop);
        let ac = self.b.use_var(asc_cur);
        let p = self.btree_load_parent(ac, bt);
        let pi = self.btree_load_parent_idx(ac, bt);
        let cnt = self.b.use_var(asc_cnt);
        let ncnt = self.b.binary(BinaryOp::Iadd, cnt, one);
        self.b.def_var(asc_cnt, ncnt);
        let has_left = self.b.icmp(IntCC::Ugt, pi, zero);
        self.b.brif(has_left, asc_found, &[], asc_next, &[]);

        self.b.switch_to_block(asc_next);
        self.b.def_var(asc_cur, p);
        self.b.jump(asc_loop, &[]);

        self.b.switch_to_block(asc_found);
        let kv_i = self.b.binary(BinaryOp::Isub, pi, one);
        self.b.def_var(kv_node_var, p);
        self.b.def_var(kv_idx_var, kv_i);
        let left_child = self.btree_load_edge(p, kv_i, bt);
        let down_steps = self.b.binary(BinaryOp::Isub, ncnt, one);
        let prev_leaf = self.btree_last_leaf(left_child, down_steps, bt);
        let prev_len = self.btree_load_len(prev_leaf, bt);
        self.b.def_var(node_var, prev_leaf);
        self.b.def_var(idx_var, prev_len);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        let kn = self.b.use_var(kv_node_var);
        let ki = self.b.use_var(kv_idx_var);
        let kp = self.btree_elem_ptr(kn, bt.keys_off, bt.k_size, ki);
        let vp = self.btree_elem_ptr(kn, bt.vals_off, bt.v_size, ki);
        (kp, vp)
    }

    fn emit_btree_find(
        &mut self,
        map_ptr: Value,
        bt: &BTreeLayout,
        q_val: V,
        q_ty: Ty,
        expr: u32,
    ) -> R<Option<(Value, Value, Value, Value)>> {
        if !self.btree_can_cmp_key(bt.k_ty, q_ty)? {
            return Ok(None);
        }
        let root = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, bt.root_node_off as i32);
        let height = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.root_height_off as i32);
        let null_p = self.b.iconst(Type::Ptr, 0);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let zero8 = self.b.iconst(Type::I8, 0);
        let one8 = self.b.iconst(Type::I8, 1);

        let found_var = self.b.declare_var(Type::I8);
        let node_var = self.b.declare_var(Type::Ptr);
        let idx_var = self.b.declare_var(Type::I64);
        let h_var = self.b.declare_var(Type::I64);
        self.b.def_var(found_var, zero8);
        self.b.def_var(node_var, root);
        self.b.def_var(idx_var, zero64);
        self.b.def_var(h_var, height);

        let has_root = self.b.icmp(IntCC::Ne, root, null_p);
        let outer_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(has_root, outer_bb, &[], done_bb, &[]);

        self.b.switch_to_block(outer_bb);
        let cur = self.b.use_var(node_var);
        let nlen = self.btree_load_len(cur, bt);
        let i_var = self.b.declare_var(Type::I64);
        self.b.def_var(i_var, zero64);
        let scan_head = self.b.create_block();
        let scan_body = self.b.create_block();
        let after_scan = self.b.create_block();
        self.b.jump(scan_head, &[]);

        self.b.switch_to_block(scan_head);
        let i = self.b.use_var(i_var);
        let more = self.b.icmp(IntCC::Ult, i, nlen);
        self.b.brif(more, scan_body, &[], after_scan, &[]);

        self.b.switch_to_block(scan_body);
        let kp = self.btree_elem_ptr(cur, bt.keys_off, bt.k_size, i);
        let Some(ord) = self.btree_cmp_key(kp, bt.k_ty, q_val, q_ty, expr)? else {
            return Ok(None);
        };
        let is_eq = self.b.icmp(IntCC::Eq, ord, zero8);
        let hit_bb = self.b.create_block();
        let cmp_gt_bb = self.b.create_block();
        self.b.brif(is_eq, hit_bb, &[], cmp_gt_bb, &[]);

        self.b.switch_to_block(hit_bb);
        self.b.def_var(found_var, one8);
        self.b.def_var(idx_var, i);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(cmp_gt_bb);
        let is_gt = self.b.icmp(IntCC::Sgt, ord, zero8);
        let next_i_bb = self.b.create_block();
        self.b.brif(is_gt, after_scan, &[], next_i_bb, &[]);

        self.b.switch_to_block(next_i_bb);
        let ni = self.b.binary(BinaryOp::Iadd, i, one64);
        self.b.def_var(i_var, ni);
        self.b.jump(scan_head, &[]);

        self.b.switch_to_block(after_scan);
        let stop_i = self.b.use_var(i_var);
        self.b.def_var(idx_var, stop_i);
        let h = self.b.use_var(h_var);
        let at_leaf = self.b.icmp(IntCC::Eq, h, zero64);
        let descend_bb = self.b.create_block();
        self.b.brif(at_leaf, done_bb, &[], descend_bb, &[]);

        self.b.switch_to_block(descend_bb);
        let child = self.btree_load_edge(cur, stop_i, bt);
        let nh = self.b.binary(BinaryOp::Isub, h, one64);
        self.b.def_var(node_var, child);
        self.b.def_var(h_var, nh);
        self.b.jump(outer_bb, &[]);

        self.b.switch_to_block(done_bb);
        Ok(Some((
            self.b.use_var(found_var),
            self.b.use_var(node_var),
            self.b.use_var(idx_var),
            self.b.use_var(h_var),
        )))
    }

    pub(super) fn emit_btree_insert(
        &mut self,
        map_ptr: Value,
        bt: &BTreeLayout,
        k_val: V,
        v_val: V,
        ret_ty: Ty,
        expr: u32,
    ) -> R<Option<V>> {
        self.emit_btree_insert_raw(map_ptr, bt, k_val, v_val, BTreeInsert::ReturnOld(ret_ty), expr)
            .map(|o| o.and_then(|(v, _)| v))
    }

    fn emit_btree_insert_val_ptr(&mut self, map_ptr: Value, bt: &BTreeLayout, k_val: V, v_val: V, expr: u32) -> R<Option<Value>> {
        self.emit_btree_insert_raw(map_ptr, bt, k_val, v_val, BTreeInsert::ReplaceValue, expr)
            .map(|o| o.map(|(_, vp)| vp))
    }

    fn emit_btree_insert_raw(
        &mut self,
        map_ptr: Value,
        bt: &BTreeLayout,
        k_val: V,
        v_val: V,
        mode: BTreeInsert,
        expr: u32,
    ) -> R<Option<(Option<V>, Value)>> {
        let opt_info = if let BTreeInsert::ReturnOld(ret_ty) = mode {
            if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(ret_ty)) {
                return Ok(None);
            }
            let opt_def = self.world.tys.a(ret_ty);
            let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
                return Ok(None);
            };
            let Some(none_v) = self.adt_variant_by_name(opt_def, "None") else {
                return Ok(None);
            };
            Some((ret_ty, some_v, none_v))
        } else {
            None
        };
        let Some(alloc_fn) = self.alloc_import("__rust_alloc") else {
            return Ok(None);
        };

        let ins_k_slot = self.slot(bt.k_size.max(1), bt.k_align)?;
        let ins_v_slot = self.slot(bt.v_size.max(1), bt.v_align)?;
        self.store(Place::Mem(ins_k_slot, None), k_val, bt.k_ty)?;
        self.store(Place::Mem(ins_v_slot, None), v_val, bt.v_ty)?;
        let med_k_slot = self.slot(bt.k_size.max(1), bt.k_align)?;
        let med_v_slot = self.slot(bt.v_size.max(1), bt.v_align)?;

        let k_ref_ty = self.world.tys.reference(bt.k_ty, false);
        let Some((found, target_node, target_idx, _)) = self.emit_btree_find(map_ptr, bt, V::Scalar(ins_k_slot), k_ref_ty, expr)? else {
            return Ok(None);
        };

        let dest = match opt_info {
            Some((ret_ty, _, _)) => self.dest(ret_ty)?,
            None => None,
        };
        let null_p0 = self.b.iconst(Type::Ptr, 0);
        let one8_0 = self.b.iconst(Type::I8, 1);
        let ret_vp_var = self.b.declare_var(Type::Ptr);
        let track_var = self.b.declare_var(Type::I8);
        self.b.def_var(ret_vp_var, null_p0);
        self.b.def_var(track_var, one8_0);
        let replace_bb = self.b.create_block();
        let insert_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(found, replace_bb, &[], insert_bb, &[]);

        self.b.switch_to_block(replace_bb);
        let vp = self.btree_elem_ptr(target_node, bt.vals_off, bt.v_size, target_idx);
        self.b.def_var(ret_vp_var, vp);
        if matches!(mode, BTreeInsert::ReplaceEntry) {
            let kp = self.btree_elem_ptr(target_node, bt.keys_off, bt.k_size, target_idx);
            self.btree_copy_one(med_k_slot, kp, bt.k_size);
            self.btree_copy_one(med_v_slot, vp, bt.v_size);
            self.btree_copy_one(kp, ins_k_slot, bt.k_size);
            self.btree_copy_one(vp, ins_v_slot, bt.v_size);
            if self.needs_drop(bt.k_ty)? {
                let pad = self.cleanup_pad()?;
                self.drop_glue(med_k_slot, bt.k_ty, pad)?;
            }
            if !self.dead() && self.needs_drop(bt.v_ty)? {
                let pad = self.cleanup_pad()?;
                self.drop_glue(med_v_slot, bt.v_ty, pad)?;
            }
            if !self.dead() {
                self.b.jump(done_bb, &[]);
            }
        } else if let Some((ret_ty, some_v, _)) = opt_info {
            let old_v = self.read(Place::Mem(vp, None), bt.v_ty)?;
            self.btree_copy_one(vp, ins_v_slot, bt.v_size);
            if self.needs_drop(bt.k_ty)? {
                let pad = self.cleanup_pad()?;
                self.drop_glue(ins_k_slot, bt.k_ty, pad)?;
            }
            if !self.dead() {
                let sv = self.construct(ret_ty, some_v, &[old_v])?;
                if let Some(d) = dest {
                    self.store(d, sv, ret_ty)?;
                }
                self.b.jump(done_bb, &[]);
            }
        } else {
            if self.needs_drop(bt.v_ty)? {
                let pad = self.cleanup_pad()?;
                self.drop_glue(vp, bt.v_ty, pad)?;
            }
            if !self.dead() {
                self.btree_copy_one(vp, ins_v_slot, bt.v_size);
                if self.needs_drop(bt.k_ty)? {
                    let pad = self.cleanup_pad()?;
                    self.drop_glue(ins_k_slot, bt.k_ty, pad)?;
                }
                if !self.dead() {
                    self.b.jump(done_bb, &[]);
                }
            }
        }

        self.b.switch_to_block(insert_bb);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let null_p = self.b.iconst(Type::Ptr, 0);
        let old_len = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.length_off as i32);
        let new_len = self.b.binary(BinaryOp::Iadd, old_len, one64);
        self.b.store(MemFlags::aligned(8), new_len, map_ptr, bt.length_off as i32);

        let is_empty_tree = self.b.icmp(IntCC::Eq, target_node, null_p);
        let init_root_bb = self.b.create_block();
        let insert_loop_init = self.b.create_block();
        let ret_none_bb = self.b.create_block();
        self.b.brif(is_empty_tree, init_root_bb, &[], insert_loop_init, &[]);

        self.b.switch_to_block(init_root_bb);
        let first_leaf = self.btree_alloc_node(alloc_fn, false, bt);
        let fk = self.btree_elem_ptr(first_leaf, bt.keys_off, bt.k_size, zero64);
        let fv = self.btree_elem_ptr(first_leaf, bt.vals_off, bt.v_size, zero64);
        self.btree_copy_one(fk, ins_k_slot, bt.k_size);
        self.btree_copy_one(fv, ins_v_slot, bt.v_size);
        self.b.def_var(ret_vp_var, fv);
        self.btree_store_len(first_leaf, one64, bt);
        self.b.store(MemFlags::aligned(8), first_leaf, map_ptr, bt.root_node_off as i32);
        self.btree_store_opt_tag(map_ptr, bt.root_tag, true);
        self.b.store(MemFlags::aligned(8), zero64, map_ptr, bt.root_height_off as i32);
        self.b.jump(ret_none_bb, &[]);

        self.b.switch_to_block(insert_loop_init);
        let ins_node_var = self.b.declare_var(Type::Ptr);
        let ins_idx_var = self.b.declare_var(Type::I64);
        let ins_int_var = self.b.declare_var(Type::I8);
        let ins_right_var = self.b.declare_var(Type::Ptr);
        let zero8 = self.b.iconst(Type::I8, 0);
        let one8 = self.b.iconst(Type::I8, 1);
        self.b.def_var(ins_node_var, target_node);
        self.b.def_var(ins_idx_var, target_idx);
        self.b.def_var(ins_int_var, zero8);
        self.b.def_var(ins_right_var, null_p);

        let ins_loop = self.b.create_block();
        self.b.jump(ins_loop, &[]);
        self.b.switch_to_block(ins_loop);

        let cur = self.b.use_var(ins_node_var);
        let idx = self.b.use_var(ins_idx_var);
        let is_int = self.b.use_var(ins_int_var);
        let right_child = self.b.use_var(ins_right_var);
        let nlen = self.btree_load_len(cur, bt);
        let cap_v = self.b.iconst(Type::I64, BTREE_CAP as u128);
        let fits = self.b.icmp(IntCC::Ult, nlen, cap_v);
        let idx_p1 = self.b.binary(BinaryOp::Iadd, idx, one64);
        let fits_bb = self.b.create_block();
        let split_bb = self.b.create_block();
        self.b.brif(fits, fits_bb, &[], split_bb, &[]);

        self.b.switch_to_block(fits_bb);
        let shift_cnt = self.b.binary(BinaryOp::Isub, nlen, idx);
        self.btree_move_elems(cur, idx_p1, cur, idx, shift_cnt, bt.keys_off, bt.k_size);
        self.btree_move_elems(cur, idx_p1, cur, idx, shift_cnt, bt.vals_off, bt.v_size);
        let dst_k = self.btree_elem_ptr(cur, bt.keys_off, bt.k_size, idx);
        let dst_v = self.btree_elem_ptr(cur, bt.vals_off, bt.v_size, idx);
        self.btree_copy_one(dst_k, ins_k_slot, bt.k_size);
        self.btree_copy_one(dst_v, ins_v_slot, bt.v_size);
        let tr_f = self.b.use_var(track_var);
        let prev_f = self.b.use_var(ret_vp_var);
        let sel_f = self.b.select(tr_f, dst_v, prev_f);
        self.b.def_var(ret_vp_var, sel_f);
        self.b.def_var(track_var, zero8);
        let nlen_p1 = self.b.binary(BinaryOp::Iadd, nlen, one64);
        let fits_int_bb = self.b.create_block();
        let fits_done_bb = self.b.create_block();
        self.b.brif(is_int, fits_int_bb, &[], fits_done_bb, &[]);

        self.b.switch_to_block(fits_int_bb);
        let idx_p2 = self.b.binary(BinaryOp::Iadd, idx_p1, one64);
        self.btree_move_elems(cur, idx_p2, cur, idx_p1, shift_cnt, bt.edges_off, 8);
        self.btree_store_edge(cur, idx_p1, right_child, bt);
        let edges_end = self.b.binary(BinaryOp::Iadd, nlen_p1, one64);
        self.btree_fix_children_parents(cur, idx_p1, edges_end, bt);
        self.b.jump(fits_done_bb, &[]);

        self.b.switch_to_block(fits_done_bb);
        self.btree_store_len(cur, nlen_p1, bt);
        self.b.jump(ret_none_bb, &[]);

        self.b.switch_to_block(split_bb);
        let right_var = self.b.declare_var(Type::Ptr);
        let alloc_int_bb = self.b.create_block();
        let alloc_leaf_bb = self.b.create_block();
        let after_alloc_bb = self.b.create_block();
        self.b.brif(is_int, alloc_int_bb, &[], alloc_leaf_bb, &[]);

        self.b.switch_to_block(alloc_int_bb);
        let rn_i = self.btree_alloc_node(alloc_fn, true, bt);
        self.b.def_var(right_var, rn_i);
        self.b.jump(after_alloc_bb, &[]);

        self.b.switch_to_block(alloc_leaf_bb);
        let rn_l = self.btree_alloc_node(alloc_fn, false, bt);
        self.b.def_var(right_var, rn_l);
        self.b.jump(after_alloc_bb, &[]);

        self.b.switch_to_block(after_alloc_bb);
        let right = self.b.use_var(right_var);
        let mid_v = self.b.iconst(Type::I64, BTREE_MID as u128);
        let four_v = self.b.iconst(Type::I64, 4);
        let six_v = self.b.iconst(Type::I64, 6);
        let seven_v = self.b.iconst(Type::I64, 7);
        let eleven_v = self.b.iconst(Type::I64, 11);
        let twelve_v = self.b.iconst(Type::I64, 12);

        let lt_mid = self.b.icmp(IntCC::Ult, idx, mid_v);
        let case_lt = self.b.create_block();
        let case_ge = self.b.create_block();
        let case_eq = self.b.create_block();
        let case_gt = self.b.create_block();
        let after_split = self.b.create_block();
        self.b.brif(lt_mid, case_lt, &[], case_ge, &[]);

        self.b.switch_to_block(case_lt);
        self.btree_move_elems(right, zero64, cur, mid_v, six_v, bt.keys_off, bt.k_size);
        self.btree_move_elems(right, zero64, cur, mid_v, six_v, bt.vals_off, bt.v_size);
        let k4 = self.btree_elem_ptr(cur, bt.keys_off, bt.k_size, four_v);
        let v4 = self.btree_elem_ptr(cur, bt.vals_off, bt.v_size, four_v);
        self.btree_copy_one(med_k_slot, k4, bt.k_size);
        self.btree_copy_one(med_v_slot, v4, bt.v_size);
        let lt_shift = self.b.binary(BinaryOp::Isub, four_v, idx);
        self.btree_move_elems(cur, idx_p1, cur, idx, lt_shift, bt.keys_off, bt.k_size);
        self.btree_move_elems(cur, idx_p1, cur, idx, lt_shift, bt.vals_off, bt.v_size);
        let lk = self.btree_elem_ptr(cur, bt.keys_off, bt.k_size, idx);
        let lv = self.btree_elem_ptr(cur, bt.vals_off, bt.v_size, idx);
        self.btree_copy_one(lk, ins_k_slot, bt.k_size);
        self.btree_copy_one(lv, ins_v_slot, bt.v_size);
        let tr_lt = self.b.use_var(track_var);
        let prev_lt = self.b.use_var(ret_vp_var);
        let sel_lt = self.b.select(tr_lt, lv, prev_lt);
        self.b.def_var(ret_vp_var, sel_lt);
        self.b.def_var(track_var, zero8);
        let lt_int_bb = self.b.create_block();
        self.b.brif(is_int, lt_int_bb, &[], after_split, &[]);
        self.b.switch_to_block(lt_int_bb);
        self.btree_move_elems(right, zero64, cur, mid_v, seven_v, bt.edges_off, 8);
        let lt_eshift = self.b.binary(BinaryOp::Isub, mid_v, idx_p1);
        let idx_p2_lt = self.b.binary(BinaryOp::Iadd, idx_p1, one64);
        self.btree_move_elems(cur, idx_p2_lt, cur, idx_p1, lt_eshift, bt.edges_off, 8);
        self.btree_store_edge(cur, idx_p1, right_child, bt);
        self.b.jump(after_split, &[]);

        self.b.switch_to_block(case_ge);
        let eq_mid = self.b.icmp(IntCC::Eq, idx, mid_v);
        self.b.brif(eq_mid, case_eq, &[], case_gt, &[]);

        self.b.switch_to_block(case_eq);
        self.btree_move_elems(right, zero64, cur, mid_v, six_v, bt.keys_off, bt.k_size);
        self.btree_move_elems(right, zero64, cur, mid_v, six_v, bt.vals_off, bt.v_size);
        self.btree_copy_one(med_k_slot, ins_k_slot, bt.k_size);
        self.btree_copy_one(med_v_slot, ins_v_slot, bt.v_size);
        let eq_int_bb = self.b.create_block();
        self.b.brif(is_int, eq_int_bb, &[], after_split, &[]);
        self.b.switch_to_block(eq_int_bb);
        self.btree_store_edge(right, zero64, right_child, bt);
        self.btree_move_elems(right, one64, cur, six_v, six_v, bt.edges_off, 8);
        self.b.jump(after_split, &[]);

        self.b.switch_to_block(case_gt);
        let k5 = self.btree_elem_ptr(cur, bt.keys_off, bt.k_size, mid_v);
        let v5 = self.btree_elem_ptr(cur, bt.vals_off, bt.v_size, mid_v);
        self.btree_copy_one(med_k_slot, k5, bt.k_size);
        self.btree_copy_one(med_v_slot, v5, bt.v_size);
        let r_idx = self.b.binary(BinaryOp::Isub, idx, six_v);
        let r_p1 = self.b.binary(BinaryOp::Iadd, r_idx, one64);
        let tail_cnt = self.b.binary(BinaryOp::Isub, eleven_v, idx);
        self.btree_move_elems(right, zero64, cur, six_v, r_idx, bt.keys_off, bt.k_size);
        self.btree_move_elems(right, zero64, cur, six_v, r_idx, bt.vals_off, bt.v_size);
        let rk = self.btree_elem_ptr(right, bt.keys_off, bt.k_size, r_idx);
        let rv = self.btree_elem_ptr(right, bt.vals_off, bt.v_size, r_idx);
        self.btree_copy_one(rk, ins_k_slot, bt.k_size);
        self.btree_copy_one(rv, ins_v_slot, bt.v_size);
        let tr_gt = self.b.use_var(track_var);
        let prev_gt = self.b.use_var(ret_vp_var);
        let sel_gt = self.b.select(tr_gt, rv, prev_gt);
        self.b.def_var(ret_vp_var, sel_gt);
        self.b.def_var(track_var, zero8);
        self.btree_move_elems(right, r_p1, cur, idx, tail_cnt, bt.keys_off, bt.k_size);
        self.btree_move_elems(right, r_p1, cur, idx, tail_cnt, bt.vals_off, bt.v_size);
        let gt_int_bb = self.b.create_block();
        self.b.brif(is_int, gt_int_bb, &[], after_split, &[]);
        self.b.switch_to_block(gt_int_bb);
        let r_p2 = self.b.binary(BinaryOp::Iadd, r_p1, one64);
        let tail_ecnt = self.b.binary(BinaryOp::Isub, twelve_v, idx_p1);
        self.btree_move_elems(right, zero64, cur, six_v, r_p1, bt.edges_off, 8);
        self.btree_store_edge(right, r_p1, right_child, bt);
        self.btree_move_elems(right, r_p2, cur, idx_p1, tail_ecnt, bt.edges_off, 8);
        self.b.jump(after_split, &[]);

        self.b.switch_to_block(after_split);
        self.btree_store_len(cur, mid_v, bt);
        self.btree_store_len(right, six_v, bt);
        let fix_split_int = self.b.create_block();
        let promote_bb = self.b.create_block();
        self.b.brif(is_int, fix_split_int, &[], promote_bb, &[]);

        self.b.switch_to_block(fix_split_int);
        self.btree_fix_children_parents(cur, zero64, six_v, bt);
        self.btree_fix_children_parents(right, zero64, seven_v, bt);
        self.b.jump(promote_bb, &[]);

        self.b.switch_to_block(promote_bb);
        let parent = self.btree_load_parent(cur, bt);
        let is_root = self.b.icmp(IntCC::Eq, parent, null_p);
        let new_root_bb = self.b.create_block();
        let cont_parent_bb = self.b.create_block();
        self.b.brif(is_root, new_root_bb, &[], cont_parent_bb, &[]);

        self.b.switch_to_block(new_root_bb);
        let nr = self.btree_alloc_node(alloc_fn, true, bt);
        let nrk = self.btree_elem_ptr(nr, bt.keys_off, bt.k_size, zero64);
        let nrv = self.btree_elem_ptr(nr, bt.vals_off, bt.v_size, zero64);
        self.btree_copy_one(nrk, med_k_slot, bt.k_size);
        self.btree_copy_one(nrv, med_v_slot, bt.v_size);
        let tr_nr = self.b.use_var(track_var);
        let prev_nr = self.b.use_var(ret_vp_var);
        let sel_nr = self.b.select(tr_nr, nrv, prev_nr);
        self.b.def_var(ret_vp_var, sel_nr);
        self.b.def_var(track_var, zero8);
        self.btree_store_edge(nr, zero64, cur, bt);
        self.btree_store_edge(nr, one64, right, bt);
        self.btree_store_len(nr, one64, bt);
        self.btree_store_parent(cur, nr, bt);
        self.btree_store_parent_idx(cur, zero64, bt);
        self.btree_store_parent(right, nr, bt);
        self.btree_store_parent_idx(right, one64, bt);
        let old_h = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.root_height_off as i32);
        let new_h = self.b.binary(BinaryOp::Iadd, old_h, one64);
        self.b.store(MemFlags::aligned(8), nr, map_ptr, bt.root_node_off as i32);
        self.btree_store_opt_tag(map_ptr, bt.root_tag, true);
        self.b.store(MemFlags::aligned(8), new_h, map_ptr, bt.root_height_off as i32);
        self.b.jump(ret_none_bb, &[]);

        self.b.switch_to_block(cont_parent_bb);
        let pidx = self.btree_load_parent_idx(cur, bt);
        self.btree_copy_one(ins_k_slot, med_k_slot, bt.k_size);
        self.btree_copy_one(ins_v_slot, med_v_slot, bt.v_size);
        self.b.def_var(ins_node_var, parent);
        self.b.def_var(ins_idx_var, pidx);
        self.b.def_var(ins_int_var, one8);
        self.b.def_var(ins_right_var, right);
        self.b.jump(ins_loop, &[]);

        self.b.switch_to_block(ret_none_bb);
        if let Some((ret_ty, _, none_v)) = opt_info {
            let nv = self.construct(ret_ty, none_v, &[])?;
            if let Some(d) = dest {
                self.store(d, nv, ret_ty)?;
            }
        }
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        let out_vp = self.b.use_var(ret_vp_var);
        let out_opt = match opt_info {
            Some((ret_ty, _, _)) => Some(match dest {
                Some(d) => self.read(d, ret_ty)?,
                None => V::Zst,
            }),
            None => None,
        };
        Ok(Some((out_opt, out_vp)))
    }

    fn emit_btree_remove(&mut self, map_ptr: Value, bt: &BTreeLayout, q_val: V, q_ty: Ty, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(ret_ty)) {
            return Ok(None);
        }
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

        let Some((found, hit_node, hit_idx, hit_h)) = self.emit_btree_find(map_ptr, bt, q_val, q_ty, expr)? else {
            return Ok(None);
        };

        let dest = self.dest(ret_ty)?;
        let hit_bb = self.b.create_block();
        let miss_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(found, hit_bb, &[], miss_bb, &[]);

        self.b.switch_to_block(miss_bb);
        let nv = self.construct(ret_ty, none_v, &[])?;
        if let Some(d) = dest {
            self.store(d, nv, ret_ty)?;
        }
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(hit_bb);
        let old_v_slot = self.slot(bt.v_size.max(1), bt.v_align)?;
        self.emit_btree_remove_at(map_ptr, bt, hit_node, hit_idx, hit_h, None, old_v_slot, dealloc_fn)?;
        if !self.dead() {
            let old_v = self.read(Place::Mem(old_v_slot, None), bt.v_ty)?;
            let sv = self.construct(ret_ty, some_v, &[old_v])?;
            if let Some(d) = dest {
                self.store(d, sv, ret_ty)?;
            }
            self.b.jump(done_bb, &[]);
        }

        self.b.switch_to_block(done_bb);
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    fn emit_btree_append(&mut self, dst: Value, src: Value, bt: &BTreeLayout, expr: u32) -> R<Option<V>> {
        let Some(dealloc) = self.alloc_import("__rust_dealloc") else {
            return Ok(None);
        };
        if self.alloc_import("__rust_alloc").is_none() || !self.btree_can_cmp_key(bt.k_ty, bt.k_ty)? {
            return Ok(None);
        }
        let k_slot = self.slot(bt.k_size.max(1), bt.k_align)?;
        let v_slot = self.slot(bt.v_size.max(1), bt.v_align)?;
        let head = self.b.create_block();
        let body = self.b.create_block();
        let done = self.b.create_block();
        let zero = self.b.iconst(Type::I64, 0);
        self.b.jump(head, &[]);
        self.b.switch_to_block(head);
        let len = self.b.load(Type::I64, MemFlags::aligned(8), src, bt.length_off as i32);
        let more = self.b.icmp(IntCC::Ne, len, zero);
        self.b.brif(more, body, &[], done, &[]);
        self.b.switch_to_block(body);
        let root = self.b.load(Type::Ptr, MemFlags::aligned(8), src, bt.root_node_off as i32);
        let height = self.b.load(Type::I64, MemFlags::aligned(8), src, bt.root_height_off as i32);
        let leaf = self.btree_first_leaf(root, height, bt);
        self.emit_btree_remove_at(src, bt, leaf, zero, zero, Some(k_slot), v_slot, dealloc)?;
        let key = self.read(Place::Mem(k_slot, None), bt.k_ty)?;
        let value = self.read(Place::Mem(v_slot, None), bt.v_ty)?;
        self.emit_btree_insert_raw(dst, bt, key, value, BTreeInsert::ReplaceEntry, expr)?
            .ok_or(Error::Unsupported("BTreeMap append insert", expr))?;
        if !self.dead() {
            self.b.jump(head, &[]);
        }
        self.b.switch_to_block(done);
        Ok(Some(V::Zst))
    }

    fn emit_btree_pop_edge(&mut self, map_ptr: Value, bt: &BTreeLayout, is_last: bool, ret_ty: Ty) -> R<Option<V>> {
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(ret_ty)) {
            return Ok(None);
        }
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
        let item_ty = self.world.tys.arg(ret_ty, 0);
        let key_only = item_ty == bt.k_ty && bt.v_size == 0;
        if !key_only && (self.world.tys.kind(item_ty) != K::Tuple || self.world.tys.args_of(item_ty) != [bt.k_ty, bt.v_ty]) {
            return Ok(None);
        }
        let len = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.length_off as i32);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let empty = self.b.icmp(IntCC::Eq, len, zero64);
        let dest = self.dest(ret_ty)?;
        let none_bb = self.b.create_block();
        let some_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(empty, none_bb, &[], some_bb, &[]);

        self.b.switch_to_block(none_bb);
        let nv = self.construct(ret_ty, none_v, &[])?;
        if let Some(d) = dest {
            self.store(d, nv, ret_ty)?;
        }
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(some_bb);
        let root = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, bt.root_node_off as i32);
        let height = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.root_height_off as i32);
        let (leaf, idx) = if !is_last {
            (self.btree_first_leaf(root, height, bt), zero64)
        } else {
            let l = self.btree_last_leaf(root, height, bt);
            let llen = self.btree_load_len(l, bt);
            (l, self.b.binary(BinaryOp::Isub, llen, one64))
        };
        let old_k_slot = self.slot(bt.k_size.max(1), bt.k_align)?;
        let old_v_slot = self.slot(bt.v_size.max(1), bt.v_align)?;
        self.emit_btree_remove_at(map_ptr, bt, leaf, idx, zero64, Some(old_k_slot), old_v_slot, dealloc_fn)?;
        if !self.dead() {
            let old_k = self.read(Place::Mem(old_k_slot, None), bt.k_ty)?;
            let item = if key_only {
                old_k
            } else {
                let old_v = self.read(Place::Mem(old_v_slot, None), bt.v_ty)?;
                self.construct(item_ty, NONE, &[old_k, old_v])?
            };
            let sv = self.construct(ret_ty, some_v, &[item])?;
            if let Some(d) = dest {
                self.store(d, sv, ret_ty)?;
            }
            self.b.jump(done_bb, &[]);
        }

        self.b.switch_to_block(done_bb);
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_btree_remove_at(
        &mut self,
        map_ptr: Value,
        bt: &BTreeLayout,
        hit_node: Value,
        hit_idx: Value,
        hit_h: Value,
        old_k_slot: Option<Value>,
        old_v_slot: Value,
        dealloc_fn: FuncId,
    ) -> R<()> {
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let null_p = self.b.iconst(Type::Ptr, 0);
        let zero8 = self.b.iconst(Type::I8, 0);
        let one8 = self.b.iconst(Type::I8, 1);

        let hit_vp = self.btree_elem_ptr(hit_node, bt.vals_off, bt.v_size, hit_idx);
        self.btree_copy_one(old_v_slot, hit_vp, bt.v_size);

        let hit_kp = self.btree_elem_ptr(hit_node, bt.keys_off, bt.k_size, hit_idx);
        if let Some(ks) = old_k_slot {
            self.btree_copy_one(ks, hit_kp, bt.k_size);
        } else if self.needs_drop(bt.k_ty)? {
            let pad = self.cleanup_pad()?;
            self.drop_glue(hit_kp, bt.k_ty, pad)?;
        }
        if self.dead() {
            return Ok(());
        }

        let old_len = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.length_off as i32);
        let new_len = self.b.binary(BinaryOp::Isub, old_len, one64);
        self.b.store(MemFlags::aligned(8), new_len, map_ptr, bt.length_off as i32);

        let del_node_var = self.b.declare_var(Type::Ptr);
        let del_idx_var = self.b.declare_var(Type::I64);
        self.b.def_var(del_node_var, hit_node);
        self.b.def_var(del_idx_var, hit_idx);

        let is_internal_hit = self.b.icmp(IntCC::Ugt, hit_h, zero64);
        let swap_succ_bb = self.b.create_block();
        let del_leaf_bb = self.b.create_block();
        self.b.brif(is_internal_hit, swap_succ_bb, &[], del_leaf_bb, &[]);

        self.b.switch_to_block(swap_succ_bb);
        let r_edge_idx = self.b.binary(BinaryOp::Iadd, hit_idx, one64);
        let r_child = self.btree_load_edge(hit_node, r_edge_idx, bt);
        let sub_h = self.b.binary(BinaryOp::Isub, hit_h, one64);
        let succ_leaf = self.btree_first_leaf(r_child, sub_h, bt);
        let sk0 = self.btree_elem_ptr(succ_leaf, bt.keys_off, bt.k_size, zero64);
        let sv0 = self.btree_elem_ptr(succ_leaf, bt.vals_off, bt.v_size, zero64);
        self.btree_copy_one(hit_kp, sk0, bt.k_size);
        self.btree_copy_one(hit_vp, sv0, bt.v_size);
        self.b.def_var(del_node_var, succ_leaf);
        self.b.def_var(del_idx_var, zero64);
        self.b.jump(del_leaf_bb, &[]);

        self.b.switch_to_block(del_leaf_bb);
        let leaf = self.b.use_var(del_node_var);
        let didx = self.b.use_var(del_idx_var);
        let llen = self.btree_load_len(leaf, bt);
        let didx_p1 = self.b.binary(BinaryOp::Iadd, didx, one64);
        let shift_cnt = self.b.binary(BinaryOp::Isub, llen, didx_p1);
        self.btree_move_elems(leaf, didx, leaf, didx_p1, shift_cnt, bt.keys_off, bt.k_size);
        self.btree_move_elems(leaf, didx, leaf, didx_p1, shift_cnt, bt.vals_off, bt.v_size);
        let new_llen = self.b.binary(BinaryOp::Isub, llen, one64);
        self.btree_store_len(leaf, new_llen, bt);

        let cur_var = self.b.declare_var(Type::Ptr);
        let cur_int_var = self.b.declare_var(Type::I8);
        self.b.def_var(cur_var, leaf);
        self.b.def_var(cur_int_var, zero8);

        let min_len_v = self.b.iconst(Type::I64, BTREE_MIN_LEN as u128);
        let fix_head = self.b.create_block();
        let fix_check_len = self.b.create_block();
        let fix_body = self.b.create_block();
        let check_root_bb = self.b.create_block();
        self.b.jump(fix_head, &[]);

        self.b.switch_to_block(fix_head);
        let cur = self.b.use_var(cur_var);
        let parent = self.btree_load_parent(cur, bt);
        let has_parent = self.b.icmp(IntCC::Ne, parent, null_p);
        self.b.brif(has_parent, fix_check_len, &[], check_root_bb, &[]);

        self.b.switch_to_block(fix_check_len);
        let clen = self.btree_load_len(cur, bt);
        let under = self.b.icmp(IntCC::Ult, clen, min_len_v);
        self.b.brif(under, fix_body, &[], check_root_bb, &[]);

        self.b.switch_to_block(fix_body);
        let cur_int = self.b.use_var(cur_int_var);
        let pidx = self.btree_load_parent_idx(cur, bt);
        let plen = self.btree_load_len(parent, bt);
        let has_left_sib = self.b.icmp(IntCC::Ugt, pidx, zero64);
        let try_left_bb = self.b.create_block();
        let try_right_check = self.b.create_block();
        let borrow_left_bb = self.b.create_block();
        self.b.brif(has_left_sib, try_left_bb, &[], try_right_check, &[]);

        self.b.switch_to_block(try_left_bb);
        let l_idx = self.b.binary(BinaryOp::Isub, pidx, one64);
        let left_sib = self.btree_load_edge(parent, l_idx, bt);
        let ls_len = self.btree_load_len(left_sib, bt);
        let can_borrow_l = self.b.icmp(IntCC::Ugt, ls_len, min_len_v);
        self.b.brif(can_borrow_l, borrow_left_bb, &[], try_right_check, &[]);

        self.b.switch_to_block(borrow_left_bb);
        self.btree_move_elems(cur, one64, cur, zero64, clen, bt.keys_off, bt.k_size);
        self.btree_move_elems(cur, one64, cur, zero64, clen, bt.vals_off, bt.v_size);
        let pk_l = self.btree_elem_ptr(parent, bt.keys_off, bt.k_size, l_idx);
        let pv_l = self.btree_elem_ptr(parent, bt.vals_off, bt.v_size, l_idx);
        let ck0 = self.btree_elem_ptr(cur, bt.keys_off, bt.k_size, zero64);
        let cv0 = self.btree_elem_ptr(cur, bt.vals_off, bt.v_size, zero64);
        self.btree_copy_one(ck0, pk_l, bt.k_size);
        self.btree_copy_one(cv0, pv_l, bt.v_size);
        let ls_last = self.b.binary(BinaryOp::Isub, ls_len, one64);
        let lsk = self.btree_elem_ptr(left_sib, bt.keys_off, bt.k_size, ls_last);
        let lsv = self.btree_elem_ptr(left_sib, bt.vals_off, bt.v_size, ls_last);
        self.btree_copy_one(pk_l, lsk, bt.k_size);
        self.btree_copy_one(pv_l, lsv, bt.v_size);
        let new_clen_l = self.b.binary(BinaryOp::Iadd, clen, one64);
        let bl_int_bb = self.b.create_block();
        let bl_done_bb = self.b.create_block();
        self.b.brif(cur_int, bl_int_bb, &[], bl_done_bb, &[]);
        self.b.switch_to_block(bl_int_bb);
        let c_edges = self.b.binary(BinaryOp::Iadd, clen, one64);
        self.btree_move_elems(cur, one64, cur, zero64, c_edges, bt.edges_off, 8);
        let moved_e = self.btree_load_edge(left_sib, ls_len, bt);
        self.btree_store_edge(cur, zero64, moved_e, bt);
        let new_c_edges = self.b.binary(BinaryOp::Iadd, new_clen_l, one64);
        self.btree_fix_children_parents(cur, zero64, new_c_edges, bt);
        self.b.jump(bl_done_bb, &[]);
        self.b.switch_to_block(bl_done_bb);
        self.btree_store_len(cur, new_clen_l, bt);
        self.btree_store_len(left_sib, ls_last, bt);
        self.b.jump(check_root_bb, &[]);

        self.b.switch_to_block(try_right_check);
        let has_right_sib = self.b.icmp(IntCC::Ult, pidx, plen);
        let try_right_bb = self.b.create_block();
        let merge_bb = self.b.create_block();
        let borrow_right_bb = self.b.create_block();
        self.b.brif(has_right_sib, try_right_bb, &[], merge_bb, &[]);

        self.b.switch_to_block(try_right_bb);
        let r_idx = self.b.binary(BinaryOp::Iadd, pidx, one64);
        let right_sib = self.btree_load_edge(parent, r_idx, bt);
        let rs_len = self.btree_load_len(right_sib, bt);
        let can_borrow_r = self.b.icmp(IntCC::Ugt, rs_len, min_len_v);
        self.b.brif(can_borrow_r, borrow_right_bb, &[], merge_bb, &[]);

        self.b.switch_to_block(borrow_right_bb);
        let pk_r = self.btree_elem_ptr(parent, bt.keys_off, bt.k_size, pidx);
        let pv_r = self.btree_elem_ptr(parent, bt.vals_off, bt.v_size, pidx);
        let cke = self.btree_elem_ptr(cur, bt.keys_off, bt.k_size, clen);
        let cve = self.btree_elem_ptr(cur, bt.vals_off, bt.v_size, clen);
        self.btree_copy_one(cke, pk_r, bt.k_size);
        self.btree_copy_one(cve, pv_r, bt.v_size);
        let rsk0 = self.btree_elem_ptr(right_sib, bt.keys_off, bt.k_size, zero64);
        let rsv0 = self.btree_elem_ptr(right_sib, bt.vals_off, bt.v_size, zero64);
        self.btree_copy_one(pk_r, rsk0, bt.k_size);
        self.btree_copy_one(pv_r, rsv0, bt.v_size);
        let rs_new_len = self.b.binary(BinaryOp::Isub, rs_len, one64);
        self.btree_move_elems(right_sib, zero64, right_sib, one64, rs_new_len, bt.keys_off, bt.k_size);
        self.btree_move_elems(right_sib, zero64, right_sib, one64, rs_new_len, bt.vals_off, bt.v_size);
        let new_clen_r = self.b.binary(BinaryOp::Iadd, clen, one64);
        let br_int_bb = self.b.create_block();
        let br_done_bb = self.b.create_block();
        self.b.brif(cur_int, br_int_bb, &[], br_done_bb, &[]);
        self.b.switch_to_block(br_int_bb);
        let moved_re = self.btree_load_edge(right_sib, zero64, bt);
        self.btree_store_edge(cur, new_clen_r, moved_re, bt);
        self.btree_store_parent(moved_re, cur, bt);
        self.btree_store_parent_idx(moved_re, new_clen_r, bt);
        let rs_new_edges = self.b.binary(BinaryOp::Iadd, rs_new_len, one64);
        self.btree_move_elems(right_sib, zero64, right_sib, one64, rs_new_edges, bt.edges_off, 8);
        self.btree_fix_children_parents(right_sib, zero64, rs_new_edges, bt);
        self.b.jump(br_done_bb, &[]);
        self.b.switch_to_block(br_done_bb);
        self.btree_store_len(cur, new_clen_r, bt);
        self.btree_store_len(right_sib, rs_new_len, bt);
        self.b.jump(check_root_bb, &[]);

        self.b.switch_to_block(merge_bb);
        let m_left_var = self.b.declare_var(Type::Ptr);
        let m_right_var = self.b.declare_var(Type::Ptr);
        let m_sep_var = self.b.declare_var(Type::I64);
        let merge_with_left = self.b.create_block();
        let merge_with_right = self.b.create_block();
        let do_merge = self.b.create_block();
        self.b.brif(has_left_sib, merge_with_left, &[], merge_with_right, &[]);

        self.b.switch_to_block(merge_with_left);
        let sep_l = self.b.binary(BinaryOp::Isub, pidx, one64);
        let ml = self.btree_load_edge(parent, sep_l, bt);
        self.b.def_var(m_left_var, ml);
        self.b.def_var(m_right_var, cur);
        self.b.def_var(m_sep_var, sep_l);
        self.b.jump(do_merge, &[]);

        self.b.switch_to_block(merge_with_right);
        let r_edge_m = self.b.binary(BinaryOp::Iadd, pidx, one64);
        let mr = self.btree_load_edge(parent, r_edge_m, bt);
        self.b.def_var(m_left_var, cur);
        self.b.def_var(m_right_var, mr);
        self.b.def_var(m_sep_var, pidx);
        self.b.jump(do_merge, &[]);

        self.b.switch_to_block(do_merge);
        let ml = self.b.use_var(m_left_var);
        let mr = self.b.use_var(m_right_var);
        let sep = self.b.use_var(m_sep_var);
        let ml_len = self.btree_load_len(ml, bt);
        let mr_len = self.btree_load_len(mr, bt);
        let sep_k = self.btree_elem_ptr(parent, bt.keys_off, bt.k_size, sep);
        let sep_v = self.btree_elem_ptr(parent, bt.vals_off, bt.v_size, sep);
        let dst_sk = self.btree_elem_ptr(ml, bt.keys_off, bt.k_size, ml_len);
        let dst_sv = self.btree_elem_ptr(ml, bt.vals_off, bt.v_size, ml_len);
        self.btree_copy_one(dst_sk, sep_k, bt.k_size);
        self.btree_copy_one(dst_sv, sep_v, bt.v_size);
        let ml_p1 = self.b.binary(BinaryOp::Iadd, ml_len, one64);
        self.btree_move_elems(ml, ml_p1, mr, zero64, mr_len, bt.keys_off, bt.k_size);
        self.btree_move_elems(ml, ml_p1, mr, zero64, mr_len, bt.vals_off, bt.v_size);
        let merged_len = self.b.binary(BinaryOp::Iadd, ml_p1, mr_len);
        let merge_int_bb = self.b.create_block();
        let merge_after_int = self.b.create_block();
        self.b.brif(cur_int, merge_int_bb, &[], merge_after_int, &[]);

        self.b.switch_to_block(merge_int_bb);
        let mr_edges = self.b.binary(BinaryOp::Iadd, mr_len, one64);
        self.btree_move_elems(ml, ml_p1, mr, zero64, mr_edges, bt.edges_off, 8);
        let merged_edges = self.b.binary(BinaryOp::Iadd, merged_len, one64);
        self.btree_fix_children_parents(ml, ml_p1, merged_edges, bt);
        self.b.jump(merge_after_int, &[]);

        self.b.switch_to_block(merge_after_int);
        self.btree_store_len(ml, merged_len, bt);
        self.btree_dealloc_node(dealloc_fn, mr, cur_int, bt);

        let sep_p1 = self.b.binary(BinaryOp::Iadd, sep, one64);
        let sep_p2 = self.b.binary(BinaryOp::Iadd, sep_p1, one64);
        let p_tail = self.b.binary(BinaryOp::Isub, plen, sep_p1);
        self.btree_move_elems(parent, sep, parent, sep_p1, p_tail, bt.keys_off, bt.k_size);
        self.btree_move_elems(parent, sep, parent, sep_p1, p_tail, bt.vals_off, bt.v_size);
        self.btree_move_elems(parent, sep_p1, parent, sep_p2, p_tail, bt.edges_off, 8);
        let new_plen = self.b.binary(BinaryOp::Isub, plen, one64);
        self.btree_store_len(parent, new_plen, bt);
        let new_pedges = self.b.binary(BinaryOp::Iadd, new_plen, one64);
        self.btree_fix_children_parents(parent, sep_p1, new_pedges, bt);

        self.b.def_var(cur_var, parent);
        self.b.def_var(cur_int_var, one8);
        self.b.jump(fix_head, &[]);

        self.b.switch_to_block(check_root_bb);
        let root_now = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, bt.root_node_off as i32);
        let root_h = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.root_height_off as i32);
        let rlen = self.btree_load_len(root_now, bt);
        let root_empty = self.b.icmp(IntCC::Eq, rlen, zero64);
        let collapse_bb = self.b.create_block();
        let ret_some_bb = self.b.create_block();
        self.b.brif(root_empty, collapse_bb, &[], ret_some_bb, &[]);

        self.b.switch_to_block(collapse_bb);
        let root_is_leaf = self.b.icmp(IntCC::Eq, root_h, zero64);
        let drop_empty_leaf = self.b.create_block();
        let shrink_root_bb = self.b.create_block();
        self.b.brif(root_is_leaf, drop_empty_leaf, &[], shrink_root_bb, &[]);

        self.b.switch_to_block(drop_empty_leaf);
        self.btree_dealloc_node(dealloc_fn, root_now, zero8, bt);
        self.b.store(MemFlags::aligned(8), null_p, map_ptr, bt.root_node_off as i32);
        self.btree_store_opt_tag(map_ptr, bt.root_tag, false);
        self.b.store(MemFlags::aligned(8), zero64, map_ptr, bt.root_height_off as i32);
        self.b.jump(ret_some_bb, &[]);

        self.b.switch_to_block(shrink_root_bb);
        let only_child = self.btree_load_edge(root_now, zero64, bt);
        self.btree_store_parent(only_child, null_p, bt);
        self.btree_dealloc_node(dealloc_fn, root_now, one8, bt);
        let nh = self.b.binary(BinaryOp::Isub, root_h, one64);
        self.b.store(MemFlags::aligned(8), only_child, map_ptr, bt.root_node_off as i32);
        self.btree_store_opt_tag(map_ptr, bt.root_tag, true);
        self.b.store(MemFlags::aligned(8), nh, map_ptr, bt.root_height_off as i32);
        self.b.jump(ret_some_bb, &[]);

        self.b.switch_to_block(ret_some_bb);
        Ok(())
    }

    #[inline(never)]
    pub(super) fn try_lower_bound_method(&mut self, name: &str, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let (recv, recv_ty) = values[0];
        if name == "cloned"
            && values.len() == 1
            && self.world.tys.kind(recv_ty) == K::Adt
            && self.world.path_eq(self.world.tys.a(recv_ty), "core::ops::range::Bound")
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.tys.a(ret_ty) == self.world.tys.a(recv_ty)
            && let [ref_ty] = *self.world.tys.args_of(recv_ty)
            && self.world.tys.kind(ref_ty) == K::Ref
            && let inner = self.world.tys.inner(ref_ty)
            && self.world.tys.args_of(ret_ty) == [inner]
            && self.world.tys.kind(inner).is_scalar_prim()
        {
            let place = self.spill(recv, recv_ty)?;
            return self.convert_bound(place, recv_ty, ret_ty, true, expr);
        }
        if !self.world.tys.kind(recv_ty).is_ref() {
            return Ok(None);
        }
        let tuple = self.world.tys.inner(recv_ty);
        if self.world.tys.kind(tuple) != K::Tuple {
            return Ok(None);
        }
        let [lo, hi] = *self.world.tys.args_of(tuple) else {
            return Ok(None);
        };
        if lo != hi || self.world.tys.kind(lo) != K::Adt || !self.world.path_eq(self.world.tys.a(lo), "core::ops::range::Bound") {
            return Ok(None);
        }
        let elem = self.world.tys.arg(lo, 0);
        if name == "contains"
            && values.len() == 2
            && ret_ty == Tys::BOOL
            && self.world.tys.kind(elem).is_int()
            && self.world.tys.kind(values[1].1).is_ref()
            && self.world.tys.inner(values[1].1) == elem
        {
            let base = self.scalar(recv, recv_ty)?;
            let ptr = self.scalar(values[1].0, values[1].1)?;
            let value = self.read(Place::Mem(ptr, None), elem)?;
            let item = self.scalar(value, elem)?;
            let signed = self.world.tys.kind(elem).is_signed();
            let yes = self.b.iconst(Type::I8, 1);
            let mut result = yes;
            for index in 0..2 {
                let field = self.project_field(Place::Mem(base, None), tuple, NONE, index, expr)?;
                let bound = self.btree_bound(field, lo, expr)?.ok_or(Error::Unsupported("range bound", expr))?;
                let check = self.b.create_block();
                let join = self.b.create_block();
                let valid = self.b.append_block_param(join, Type::I8);
                self.b.brif(bound.unbounded, join, &[yes], check, &[]);
                self.b.switch_to_block(check);
                let limit = self.read(bound.payload, elem)?;
                let limit = self.scalar(limit, elem)?;
                let (a, b) = if index == 0 { (limit, item) } else { (item, limit) };
                let strict = self.b.icmp(if signed { IntCC::Slt } else { IntCC::Ult }, a, b);
                let inclusive = self.b.icmp(if signed { IntCC::Sle } else { IntCC::Ule }, a, b);
                let ok = self.b.select(bound.excluded, strict, inclusive);
                self.b.jump(join, &[ok]);
                self.b.switch_to_block(join);
                result = self.b.binary(BinaryOp::Band, result, valid);
            }
            return Ok(Some(V::Scalar(result)));
        }
        if matches!(name, "start_bound" | "end_bound")
            && values.len() == 1
            && self.world.tys.kind(ret_ty) == K::Adt
            && self.world.tys.a(ret_ty) == self.world.tys.a(lo)
            && let [out] = *self.world.tys.args_of(ret_ty)
            && self.world.tys.kind(out) == K::Ref
            && self.world.tys.inner(out) == elem
        {
            let ptr = self.scalar(recv, recv_ty)?;
            let field = self.project_field(Place::Mem(ptr, None), tuple, NONE, u32::from(name == "end_bound"), expr)?;
            return self.convert_bound(field, lo, ret_ty, false, expr);
        }
        Ok(None)
    }

    fn convert_bound(&mut self, place: Place, source: Ty, target: Ty, cloned: bool, expr: u32) -> R<Option<V>> {
        let def = self.world.tys.a(source);
        let Some(bound) = self.btree_bound(place, source, expr)? else {
            return Ok(None);
        };
        let dest = self.dest(target)?.ok_or(Error::Unsupported("range bound destination", expr))?;
        let done = self.b.create_block();
        let empty = self.b.create_block();
        let payload = self.b.create_block();
        self.b.brif(bound.unbounded, empty, &[], payload, &[]);
        self.b.switch_to_block(empty);
        let unbounded = self
            .adt_variant_by_name(def, "Unbounded")
            .ok_or(Error::Unsupported("range bound variant", expr))?;
        let output = self.construct(target, unbounded, &[])?;
        self.store(dest, output, target)?;
        self.b.jump(done, &[]);
        self.b.switch_to_block(payload);
        let value = if cloned {
            let reference = self.read(bound.payload, bound.ty)?;
            let ptr = self.scalar(reference, bound.ty)?;
            self.read(Place::Mem(ptr, None), self.world.tys.inner(bound.ty))?
        } else {
            V::Scalar(self.place_addr(bound.payload, bound.ty, expr)?)
        };
        let exc = self.b.create_block();
        let inc = self.b.create_block();
        self.b.brif(bound.excluded, exc, &[], inc, &[]);
        for (block, name) in [(exc, "Excluded"), (inc, "Included")] {
            self.b.switch_to_block(block);
            let variant = self
                .adt_variant_by_name(def, name)
                .ok_or(Error::Unsupported("range bound variant", expr))?;
            let output = self.construct(target, variant, &[value])?;
            self.store(dest, output, target)?;
            self.b.jump(done, &[]);
        }
        self.b.switch_to_block(done);
        self.read(dest, target).map(Some)
    }

    fn btree_bound(&mut self, place: Place, ty: Ty, expr: u32) -> R<Option<BTreeBound>> {
        let def = self.world.tys.a(ty);
        let Some(inc) = self.adt_variant_by_name(def, "Included") else {
            return Ok(None);
        };
        let Some(exc) = self.adt_variant_by_name(def, "Excluded") else {
            return Ok(None);
        };
        let Some(unb) = self.adt_variant_by_name(def, "Unbounded") else {
            return Ok(None);
        };
        let Some(unbounded) = self.variant_test(place, ty, unb)? else {
            return Ok(None);
        };
        let Some(excluded) = self.variant_test(place, ty, exc)? else {
            return Ok(None);
        };
        let inner = self.world.tys.arg(ty, 0);
        let included_place = self.project_field_any(place, ty, inc, 0, expr)?;
        let excluded_place = self.project_field_any(place, ty, exc, 0, expr)?;
        let a = self.place_addr(included_place, inner, expr)?;
        let b = self.place_addr(excluded_place, inner, expr)?;
        let payload = Place::Mem(self.b.select(excluded, b, a), None);
        Ok(Some(BTreeBound {
            unbounded,
            excluded,
            payload,
            ty: inner,
        }))
    }

    fn btree_check_bounds(&mut self, start: BTreeBound, end: BTreeBound, expr: u32) -> R<()> {
        let skip = self.b.binary(BinaryOp::Bor, start.unbounded, end.unbounded);
        let check = self.b.create_block();
        let valid = self.b.create_block();
        self.b.brif(skip, valid, &[], check, &[]);
        self.b.switch_to_block(check);
        let def = self
            .world
            .path_def("core::cmp::Ordering")
            .ok_or(Error::Unsupported("Ordering", expr))?;
        let ord_ty = self.world.tys.adt(def, &[]);
        let ord = self.emit_value_cmp(start.payload, end.payload, start.ty, ord_ty, expr)?;
        let cmp = self.scalar(ord, ord_ty)?;
        let zero = self.b.iconst(Type::I8, 0);
        let reversed = self.b.icmp(IntCC::Sgt, cmp, zero);
        let panic = self.b.create_block();
        let ordered = self.b.create_block();
        self.b.brif(reversed, panic, &[], ordered, &[]);
        self.b.switch_to_block(panic);
        self.b.set_cold(panic);
        self.emit_panic_msg(None, "range start is greater than range end in BTreeMap", expr)?;
        self.b.switch_to_block(ordered);
        let equal = self.b.icmp(IntCC::Eq, cmp, zero);
        let exclusive = self.b.binary(BinaryOp::Band, start.excluded, end.excluded);
        let invalid = self.b.binary(BinaryOp::Band, equal, exclusive);
        let panic = self.b.create_block();
        self.b.brif(invalid, panic, &[], valid, &[]);
        self.b.switch_to_block(panic);
        self.b.set_cold(panic);
        self.emit_panic_msg(None, "range start and end are equal and excluded in BTreeMap", expr)?;
        self.b.switch_to_block(valid);
        Ok(())
    }

    fn btree_open_edge(&mut self, root: Value, height: Value, bt: &BTreeLayout, is_start: bool) -> (Value, Value) {
        if is_start {
            (self.btree_first_leaf(root, height, bt), self.b.iconst(Type::I64, 0))
        } else {
            let leaf = self.btree_last_leaf(root, height, bt);
            (leaf, self.btree_load_len(leaf, bt))
        }
    }

    fn emit_btree_bound_edge(
        &mut self,
        root: Value,
        height: Value,
        bt: &BTreeLayout,
        spec: &BoundSpec,
        is_start: bool,
        expr: u32,
    ) -> R<Option<(Value, Value)>> {
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let zero8 = self.b.iconst(Type::I8, 0);

        if matches!(spec, BoundSpec::Unbounded) {
            return Ok(Some(self.btree_open_edge(root, height, bt, is_start)));
        }
        let out_node_var = self.b.declare_var(Type::Ptr);
        let out_idx_var = self.b.declare_var(Type::I64);
        let done_bb = self.b.create_block();
        if let BoundSpec::Dynamic(bound) = spec {
            let open = self.b.create_block();
            let bounded = self.b.create_block();
            self.b.brif(bound.unbounded, open, &[], bounded, &[]);
            self.b.switch_to_block(open);
            let (node, index) = self.btree_open_edge(root, height, bt, is_start);
            self.b.def_var(out_node_var, node);
            self.b.def_var(out_idx_var, index);
            self.b.jump(done_bb, &[]);
            self.b.switch_to_block(bounded);
        }
        let (q_val, q_ty, want_after_eq) = match spec {
            BoundSpec::Unbounded => unreachable!(),
            BoundSpec::Included(v, t) => (*v, *t, self.b.iconst(Type::I8, (!is_start) as u128)),
            BoundSpec::Excluded(v, t) => (*v, *t, self.b.iconst(Type::I8, is_start as u128)),
            BoundSpec::Dynamic(bound) => {
                let after = if is_start {
                    bound.excluded
                } else {
                    self.b.icmp(IntCC::Eq, bound.excluded, zero8)
                };
                (self.read(bound.payload, bound.ty)?, bound.ty, after)
            }
        };
        if !self.btree_can_cmp_key(bt.k_ty, q_ty)? {
            return Ok(None);
        }

        let cur_var = self.b.declare_var(Type::Ptr);
        let h_var = self.b.declare_var(Type::I64);
        self.b.def_var(cur_var, root);
        self.b.def_var(h_var, height);
        let outer_bb = self.b.create_block();
        self.b.jump(outer_bb, &[]);

        self.b.switch_to_block(outer_bb);
        let cur = self.b.use_var(cur_var);
        let h = self.b.use_var(h_var);
        let nlen = self.btree_load_len(cur, bt);
        let i_var = self.b.declare_var(Type::I64);
        self.b.def_var(i_var, zero64);
        let scan_head = self.b.create_block();
        let scan_body = self.b.create_block();
        let after_scan = self.b.create_block();
        self.b.jump(scan_head, &[]);

        self.b.switch_to_block(scan_head);
        let i = self.b.use_var(i_var);
        let more = self.b.icmp(IntCC::Ult, i, nlen);
        self.b.brif(more, scan_body, &[], after_scan, &[]);

        self.b.switch_to_block(scan_body);
        let kp = self.btree_elem_ptr(cur, bt.keys_off, bt.k_size, i);
        let Some(ord) = self.btree_cmp_key(kp, bt.k_ty, q_val, q_ty, expr)? else {
            return Ok(None);
        };
        let is_eq = self.b.icmp(IntCC::Eq, ord, zero8);
        let eq_bb = self.b.create_block();
        let cmp_gt_bb = self.b.create_block();
        self.b.brif(is_eq, eq_bb, &[], cmp_gt_bb, &[]);

        self.b.switch_to_block(eq_bb);
        let at_leaf_eq = self.b.icmp(IntCC::Eq, h, zero64);
        let eq_leaf_bb = self.b.create_block();
        let eq_int_bb = self.b.create_block();
        self.b.brif(at_leaf_eq, eq_leaf_bb, &[], eq_int_bb, &[]);

        self.b.switch_to_block(eq_leaf_bb);
        let next = self.b.binary(BinaryOp::Iadd, i, one64);
        let leaf_i = self.b.select(want_after_eq, next, i);
        self.b.def_var(out_node_var, cur);
        self.b.def_var(out_idx_var, leaf_i);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(eq_int_bb);
        let sub_h = self.b.binary(BinaryOp::Isub, h, one64);
        let after = self.b.create_block();
        let before = self.b.create_block();
        self.b.brif(want_after_eq, after, &[], before, &[]);
        self.b.switch_to_block(after);
        let i_p1 = self.b.binary(BinaryOp::Iadd, i, one64);
        let child = self.btree_load_edge(cur, i_p1, bt);
        let leaf = self.btree_first_leaf(child, sub_h, bt);
        self.b.def_var(out_node_var, leaf);
        self.b.def_var(out_idx_var, zero64);
        self.b.jump(done_bb, &[]);
        self.b.switch_to_block(before);
        let child = self.btree_load_edge(cur, i, bt);
        let leaf = self.btree_last_leaf(child, sub_h, bt);
        let llen = self.btree_load_len(leaf, bt);
        self.b.def_var(out_node_var, leaf);
        self.b.def_var(out_idx_var, llen);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(cmp_gt_bb);
        let is_gt = self.b.icmp(IntCC::Sgt, ord, zero8);
        let next_i_bb = self.b.create_block();
        self.b.brif(is_gt, after_scan, &[], next_i_bb, &[]);

        self.b.switch_to_block(next_i_bb);
        let ni = self.b.binary(BinaryOp::Iadd, i, one64);
        self.b.def_var(i_var, ni);
        self.b.jump(scan_head, &[]);

        self.b.switch_to_block(after_scan);
        let stop_i = self.b.use_var(i_var);
        let at_leaf = self.b.icmp(IntCC::Eq, h, zero64);
        let ret_leaf_bb = self.b.create_block();
        let descend_bb = self.b.create_block();
        self.b.brif(at_leaf, ret_leaf_bb, &[], descend_bb, &[]);

        self.b.switch_to_block(ret_leaf_bb);
        self.b.def_var(out_node_var, cur);
        self.b.def_var(out_idx_var, stop_i);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(descend_bb);
        let child = self.btree_load_edge(cur, stop_i, bt);
        let nh = self.b.binary(BinaryOp::Isub, h, one64);
        self.b.def_var(cur_var, child);
        self.b.def_var(h_var, nh);
        self.b.jump(outer_bb, &[]);

        self.b.switch_to_block(done_bb);
        Ok(Some((self.b.use_var(out_node_var), self.b.use_var(out_idx_var))))
    }

    fn emit_btree_range_init(
        &mut self,
        map_ptr: Value,
        bt: &BTreeLayout,
        bounds_val: V,
        bounds_ty: Ty,
        ret_ty: Ty,
        expr: u32,
    ) -> R<Option<V>> {
        let Some(rl) = self.btree_range_layout(ret_ty)? else {
            return Ok(None);
        };
        if self.world.tys.kind(bounds_ty) == K::Tuple && self.world.tys.args_of(bounds_ty).len() == 2 {
            let ty = self.world.tys.arg(bounds_ty, 0);
            if self.world.tys.arg(bounds_ty, 1) != ty
                || self.world.tys.kind(ty) != K::Adt
                || self.world.path_small(self.world.tys.a(ty)) != "core::ops::range::Bound"
                || !self.btree_can_cmp_key(bt.k_ty, self.world.tys.arg(ty, 0))?
            {
                return Ok(None);
            }
            let pair = self.spill(bounds_val, bounds_ty)?;
            let left = self.project_field_any(pair, bounds_ty, NONE, 0, expr)?;
            let right = self.project_field_any(pair, bounds_ty, NONE, 1, expr)?;
            let Some(start) = self.btree_bound(left, ty, expr)? else {
                return Ok(None);
            };
            let Some(end) = self.btree_bound(right, ty, expr)? else {
                return Ok(None);
            };
            self.btree_check_bounds(start, end, expr)?;
            let specs = (BoundSpec::Dynamic(start), BoundSpec::Dynamic(end), None);
            let result = self.emit_btree_range_edges(map_ptr, bt, &rl, specs, ret_ty, expr)?;
            if self.needs_drop(bounds_ty)? {
                let addr = self.place_addr(pair, bounds_ty, expr)?;
                let pad = self.cleanup_pad()?;
                self.drop_glue(addr, bounds_ty, pad)?;
            }
            return Ok(result);
        }
        if self.world.tys.kind(bounds_ty) != K::Adt {
            return Ok(None);
        }
        let bdef = self.world.tys.a(bounds_ty);
        let bpath = self.world.path(bdef);
        let (start_spec, end_spec, exhausted_flag) = match bpath.as_str() {
            "core::ops::range::RangeFull" => (BoundSpec::Unbounded, BoundSpec::Unbounded, None),
            "core::ops::range::RangeTo" => {
                let p = self.spill(bounds_val, bounds_ty)?;
                let addr = self.place_addr(p, bounds_ty, expr)?;
                let Some((off, end_ty)) = self.field_offset_by_name(bounds_ty, "end")? else {
                    return Ok(None);
                };
                let ep = self.ptr_add(addr, off);
                let ev = self.read(Place::Mem(ep, None), end_ty)?;
                (BoundSpec::Unbounded, BoundSpec::Excluded(ev, end_ty), None)
            }
            "core::ops::range::RangeToInclusive" => {
                let p = self.spill(bounds_val, bounds_ty)?;
                let addr = self.place_addr(p, bounds_ty, expr)?;
                let Some((off, end_ty)) = self.field_offset_by_name(bounds_ty, "end")? else {
                    return Ok(None);
                };
                let ep = self.ptr_add(addr, off);
                let ev = self.read(Place::Mem(ep, None), end_ty)?;
                (BoundSpec::Unbounded, BoundSpec::Included(ev, end_ty), None)
            }
            "core::ops::range::RangeFrom" => {
                let p = self.spill(bounds_val, bounds_ty)?;
                let addr = self.place_addr(p, bounds_ty, expr)?;
                let Some((off, start_ty)) = self.field_offset_by_name(bounds_ty, "start")? else {
                    return Ok(None);
                };
                let sp = self.ptr_add(addr, off);
                let sv = self.read(Place::Mem(sp, None), start_ty)?;
                (BoundSpec::Included(sv, start_ty), BoundSpec::Unbounded, None)
            }
            "core::ops::range::Range" => {
                let p = self.spill(bounds_val, bounds_ty)?;
                let addr = self.place_addr(p, bounds_ty, expr)?;
                let Some((s_off, s_ty)) = self.field_offset_by_name(bounds_ty, "start")? else {
                    return Ok(None);
                };
                let Some((e_off, e_ty)) = self.field_offset_by_name(bounds_ty, "end")? else {
                    return Ok(None);
                };
                let sp = self.ptr_add(addr, s_off);
                let sv = self.read(Place::Mem(sp, None), s_ty)?;
                let ep = self.ptr_add(addr, e_off);
                let ev = self.read(Place::Mem(ep, None), e_ty)?;
                (BoundSpec::Included(sv, s_ty), BoundSpec::Excluded(ev, e_ty), None)
            }
            "core::ops::range::RangeInclusive" => {
                let p = self.spill(bounds_val, bounds_ty)?;
                let addr = self.place_addr(p, bounds_ty, expr)?;
                let Some((s_off, s_ty)) = self.field_offset_by_name(bounds_ty, "start")? else {
                    return Ok(None);
                };
                let Some((e_off, e_ty)) = self.field_offset_by_name(bounds_ty, "end")? else {
                    return Ok(None);
                };
                let Some((x_off, _)) = self.field_offset_by_name(bounds_ty, "exhausted")? else {
                    return Ok(None);
                };
                let sp = self.ptr_add(addr, s_off);
                let sv = self.read(Place::Mem(sp, None), s_ty)?;
                let ep = self.ptr_add(addr, e_off);
                let ev = self.read(Place::Mem(ep, None), e_ty)?;
                let ex = self.b.load(Type::I8, MemFlags::aligned(1), addr, x_off as i32);
                (BoundSpec::Included(sv, s_ty), BoundSpec::Included(ev, e_ty), Some(ex))
            }
            _ => return Ok(None),
        };
        if let BoundSpec::Included(_, t) | BoundSpec::Excluded(_, t) = start_spec
            && !self.btree_can_cmp_key(rl.bt.k_ty, t)?
        {
            return Ok(None);
        }
        if let BoundSpec::Included(_, t) | BoundSpec::Excluded(_, t) = end_spec
            && !self.btree_can_cmp_key(rl.bt.k_ty, t)?
        {
            return Ok(None);
        }

        self.emit_btree_range_edges(map_ptr, bt, &rl, (start_spec, end_spec, exhausted_flag), ret_ty, expr)
    }

    fn emit_btree_range_edges(
        &mut self,
        map_ptr: Value,
        bt: &BTreeLayout,
        rl: &BTreeRangeLayout,
        (start_spec, end_spec, exhausted_flag): (BoundSpec, BoundSpec, Option<Value>),
        ret_ty: Ty,
        expr: u32,
    ) -> R<Option<V>> {
        let out_lay = self.lay(ret_ty)?;
        let out_slot = self.slot(out_lay.size.max(1), out_lay.align.max(1))?;
        let null_p = self.b.iconst(Type::Ptr, 0);
        let zero64 = self.b.iconst(Type::I64, 0);
        self.b.store(MemFlags::aligned(8), null_p, out_slot, rl.front_node_off as i32);
        self.btree_store_opt_tag(out_slot, rl.front_tag, false);
        self.b.store(MemFlags::aligned(8), zero64, out_slot, rl.front_height_off as i32);
        self.b.store(MemFlags::aligned(8), zero64, out_slot, rl.front_idx_off as i32);
        self.b.store(MemFlags::aligned(8), null_p, out_slot, rl.back_node_off as i32);
        self.btree_store_opt_tag(out_slot, rl.back_tag, false);
        self.b.store(MemFlags::aligned(8), zero64, out_slot, rl.back_height_off as i32);
        self.b.store(MemFlags::aligned(8), zero64, out_slot, rl.back_idx_off as i32);

        if let (BoundSpec::Included(sv, st), BoundSpec::Excluded(ev, et)) | (BoundSpec::Included(sv, st), BoundSpec::Included(ev, et)) =
            (&start_spec, &end_spec)
        {
            let s_lay = self.lay(*st)?;
            let s_slot = self.slot(s_lay.size.max(1), s_lay.align.max(1))?;
            self.store(Place::Mem(s_slot, None), *sv, *st)?;
            let Some(ord_def) = self.world.path_def("core::cmp::Ordering") else {
                return Ok(None);
            };
            let ord_ty = self.world.tys.adt(ord_def, &[]);
            let e_lay = self.lay(*et)?;
            let e_slot = self.slot(e_lay.size.max(1), e_lay.align.max(1))?;
            self.store(Place::Mem(e_slot, None), *ev, *et)?;
            let ord_v = self.emit_value_cmp(Place::Mem(s_slot, None), Place::Mem(e_slot, None), *st, ord_ty, expr)?;
            let ord_s = self.scalar(ord_v, ord_ty)?;
            let zero8 = self.b.iconst(Type::I8, 0);
            let bad = self.b.icmp(IntCC::Sgt, ord_s, zero8);
            let panic_bb = self.b.create_block();
            let ok_bb = self.b.create_block();
            self.b.brif(bad, panic_bb, &[], ok_bb, &[]);
            self.b.switch_to_block(panic_bb);
            self.b.set_cold(panic_bb);
            self.emit_panic_msg(None, "range start is greater than range end in BTreeMap", expr)?;
            self.b.switch_to_block(ok_bb);
        }

        let root = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, bt.root_node_off as i32);
        let height = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.root_height_off as i32);
        let has_root = self.b.icmp(IntCC::Ne, root, null_p);
        let do_init = if let Some(ex) = exhausted_flag {
            let zero8 = self.b.iconst(Type::I8, 0);
            let not_ex = self.b.icmp(IntCC::Eq, ex, zero8);
            self.b.binary(BinaryOp::Band, has_root, not_ex)
        } else {
            has_root
        };
        let fill_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(do_init, fill_bb, &[], done_bb, &[]);

        self.b.switch_to_block(fill_bb);
        let Some((f_node, f_idx)) = self.emit_btree_bound_edge(root, height, bt, &start_spec, true, expr)? else {
            return Ok(None);
        };
        let Some((b_node, b_idx)) = self.emit_btree_bound_edge(root, height, bt, &end_spec, false, expr)? else {
            return Ok(None);
        };
        self.b.store(MemFlags::aligned(8), f_node, out_slot, rl.front_node_off as i32);
        self.btree_store_opt_tag(out_slot, rl.front_tag, true);
        self.b.store(MemFlags::aligned(8), zero64, out_slot, rl.front_height_off as i32);
        self.b.store(MemFlags::aligned(8), f_idx, out_slot, rl.front_idx_off as i32);
        self.b.store(MemFlags::aligned(8), b_node, out_slot, rl.back_node_off as i32);
        self.btree_store_opt_tag(out_slot, rl.back_tag, true);
        self.b.store(MemFlags::aligned(8), zero64, out_slot, rl.back_height_off as i32);
        self.b.store(MemFlags::aligned(8), b_idx, out_slot, rl.back_idx_off as i32);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        self.canonical_owned(out_slot, ret_ty).map(Some)
    }

    pub(super) fn emit_btree_iter_init(&mut self, map_ptr: Value, bt: &BTreeLayout, ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let Some(il) = self.btree_iter_layout(ret_ty)? else {
            return Ok(None);
        };
        let lay = self.lay(ret_ty)?;
        let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
        let len = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.length_off as i32);
        self.b.store(MemFlags::aligned(8), len, slot, il.length_off as i32);
        let zero64 = self.b.iconst(Type::I64, 0);
        let is_empty = self.b.icmp(IntCC::Eq, len, zero64);
        let empty_bb = self.b.create_block();
        let non_empty_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(is_empty, empty_bb, &[], non_empty_bb, &[]);

        self.b.switch_to_block(empty_bb);
        let nf = self.construct(il.front_opt_ty, il.opt_none_v, &[])?;
        let nb = self.construct(il.back_opt_ty, il.opt_none_v, &[])?;
        let fp = self.ptr_add(slot, il.front_opt_off);
        let bp = self.ptr_add(slot, il.back_opt_off);
        self.store(Place::Mem(fp, None), nf, il.front_opt_ty)?;
        self.store(Place::Mem(bp, None), nb, il.back_opt_ty)?;
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(non_empty_bb);
        let root = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, bt.root_node_off as i32);
        let height = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.root_height_off as i32);
        let f_leaf = self.btree_first_leaf(root, height, bt);
        let b_leaf = self.btree_last_leaf(root, height, bt);
        let b_len = self.btree_load_len(b_leaf, bt);
        let edge_lay = self.lay(il.edge_ty)?;
        let fe_slot = self.slot(edge_lay.size.max(1), edge_lay.align.max(1))?;
        self.b.store(MemFlags::aligned(8), f_leaf, fe_slot, il.edge_node_off as i32);
        self.b.store(MemFlags::aligned(8), zero64, fe_slot, il.edge_height_off as i32);
        self.b.store(MemFlags::aligned(8), zero64, fe_slot, il.edge_idx_off as i32);
        let fe_v = self.canonical_owned(fe_slot, il.edge_ty)?;
        let fl_v = self.construct(il.lazy_ty, il.lazy_edge_v, &[fe_v])?;
        let fopt = self.construct(il.front_opt_ty, il.opt_some_v, &[fl_v])?;
        let fp2 = self.ptr_add(slot, il.front_opt_off);
        self.store(Place::Mem(fp2, None), fopt, il.front_opt_ty)?;

        let be_slot = self.slot(edge_lay.size.max(1), edge_lay.align.max(1))?;
        self.b.store(MemFlags::aligned(8), b_leaf, be_slot, il.edge_node_off as i32);
        self.b.store(MemFlags::aligned(8), zero64, be_slot, il.edge_height_off as i32);
        self.b.store(MemFlags::aligned(8), b_len, be_slot, il.edge_idx_off as i32);
        let be_v = self.canonical_owned(be_slot, il.edge_ty)?;
        let bl_v = self.construct(il.lazy_ty, il.lazy_edge_v, &[be_v])?;
        let bopt = self.construct(il.back_opt_ty, il.opt_some_v, &[bl_v])?;
        let bp2 = self.ptr_add(slot, il.back_opt_off);
        self.store(Place::Mem(bp2, None), bopt, il.back_opt_ty)?;
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        let _ = expr;
        self.canonical_owned(slot, ret_ty).map(Some)
    }

    #[allow(clippy::too_many_arguments)]
    fn btree_store_iter_edge(
        &mut self,
        iter_ptr: Value,
        opt_off: u64,
        opt_ty: Ty,
        il: &BTreeIterLayout,
        node: Value,
        height: Value,
        idx: Value,
    ) -> R<()> {
        let edge_lay = self.lay(il.edge_ty)?;
        let ne_slot = self.slot(edge_lay.size.max(1), edge_lay.align.max(1))?;
        self.b.store(MemFlags::aligned(8), node, ne_slot, il.edge_node_off as i32);
        self.b.store(MemFlags::aligned(8), height, ne_slot, il.edge_height_off as i32);
        self.b.store(MemFlags::aligned(8), idx, ne_slot, il.edge_idx_off as i32);
        let ne_v = self.canonical_owned(ne_slot, il.edge_ty)?;
        let nl_v = self.construct(il.lazy_ty, il.lazy_edge_v, &[ne_v])?;
        let nopt = self.construct(opt_ty, il.opt_some_v, &[nl_v])?;
        let opt_addr = self.ptr_add(iter_ptr, opt_off);
        self.store(Place::Mem(opt_addr, None), nopt, opt_ty)?;
        Ok(())
    }

    fn emit_btree_deallocating_end(&mut self, iter_ptr: Value, il: &BTreeIterLayout, expr: u32) -> R<()> {
        let Some(dealloc_fn) = self.alloc_import("__rust_dealloc") else {
            return Ok(());
        };
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let null_p = self.b.iconst(Type::Ptr, 0);
        let opt_addr = self.ptr_add(iter_ptr, il.front_opt_off);
        let opt_place = Place::Mem(opt_addr, None);
        let Some(is_some) = self.variant_test(opt_place, il.front_opt_ty, il.opt_some_v)? else {
            return Ok(());
        };
        let free_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(is_some, free_bb, &[], done_bb, &[]);

        self.b.switch_to_block(free_bb);
        let lazy_p = self.project_field_any(opt_place, il.front_opt_ty, il.opt_some_v, 0, expr)?;
        let Some(is_root) = self.variant_test(lazy_p, il.lazy_ty, il.lazy_root_v)? else {
            self.b.jump(done_bb, &[]);
            self.b.switch_to_block(done_bb);
            return Ok(());
        };
        let cur_var = self.b.declare_var(Type::Ptr);
        let h_var = self.b.declare_var(Type::I64);
        let from_root_bb = self.b.create_block();
        let from_edge_bb = self.b.create_block();
        let clear_bb = self.b.create_block();
        let loop_bb = self.b.create_block();
        let body_bb = self.b.create_block();
        self.b.brif(is_root, from_root_bb, &[], from_edge_bb, &[]);

        self.b.switch_to_block(from_root_bb);
        let rp = self.project_field_any(lazy_p, il.lazy_ty, il.lazy_root_v, 0, expr)?;
        let raddr = self.place_addr(rp, il.root_ty, expr)?;
        let rnode = self.b.load(Type::Ptr, MemFlags::aligned(8), raddr, il.root_node_off as i32);
        let rheight = self.b.load(Type::I64, MemFlags::aligned(8), raddr, il.root_height_off as i32);
        let leaf = self.btree_first_leaf(rnode, rheight, &il.bt);
        self.b.def_var(cur_var, leaf);
        self.b.def_var(h_var, zero64);
        self.b.jump(clear_bb, &[]);

        self.b.switch_to_block(from_edge_bb);
        let ep = self.project_field_any(lazy_p, il.lazy_ty, il.lazy_edge_v, 0, expr)?;
        let eaddr = self.place_addr(ep, il.edge_ty, expr)?;
        let enode = self.b.load(Type::Ptr, MemFlags::aligned(8), eaddr, il.edge_node_off as i32);
        let eheight = self.b.load(Type::I64, MemFlags::aligned(8), eaddr, il.edge_height_off as i32);
        self.b.def_var(cur_var, enode);
        self.b.def_var(h_var, eheight);
        self.b.jump(clear_bb, &[]);

        self.b.switch_to_block(clear_bb);
        let fn_none = self.construct(il.front_opt_ty, il.opt_none_v, &[])?;
        self.store(opt_place, fn_none, il.front_opt_ty)?;
        let bn_none = self.construct(il.back_opt_ty, il.opt_none_v, &[])?;
        let back_addr = self.ptr_add(iter_ptr, il.back_opt_off);
        self.store(Place::Mem(back_addr, None), bn_none, il.back_opt_ty)?;
        self.b.jump(loop_bb, &[]);

        self.b.switch_to_block(loop_bb);
        let cur = self.b.use_var(cur_var);
        let is_null = self.b.icmp(IntCC::Eq, cur, null_p);
        self.b.brif(is_null, done_bb, &[], body_bb, &[]);

        self.b.switch_to_block(body_bb);
        let h = self.b.use_var(h_var);
        let parent = self.btree_load_parent(cur, &il.bt);
        let is_int = self.b.icmp(IntCC::Ne, h, zero64);
        self.btree_dealloc_node(dealloc_fn, cur, is_int, &il.bt);
        let nh = self.b.binary(BinaryOp::Iadd, h, one64);
        self.b.def_var(cur_var, parent);
        self.b.def_var(h_var, nh);
        self.b.jump(loop_bb, &[]);

        self.b.switch_to_block(done_bb);
        Ok(())
    }

    fn emit_btree_dying_advance(&mut self, iter_ptr: Value, il: &BTreeIterLayout, is_back: bool, expr: u32) -> R<Option<(Value, Value)>> {
        let Some(dealloc_fn) = self.alloc_import("__rust_dealloc") else {
            return Ok(None);
        };
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let opt_off = if is_back { il.back_opt_off } else { il.front_opt_off };
        let opt_ty = if is_back { il.back_opt_ty } else { il.front_opt_ty };
        let opt_addr = self.ptr_add(iter_ptr, opt_off);
        let lazy_p = self.project_field_any(Place::Mem(opt_addr, None), opt_ty, il.opt_some_v, 0, expr)?;
        let node_var = self.b.declare_var(Type::Ptr);
        let idx_var = self.b.declare_var(Type::I64);
        let h_var = self.b.declare_var(Type::I64);
        let from_root_bb = self.b.create_block();
        let from_edge_bb = self.b.create_block();
        let ascend_bb = self.b.create_block();
        let up_bb = self.b.create_block();
        let yield_bb = self.b.create_block();
        if let Some(is_root) = self.variant_test(lazy_p, il.lazy_ty, il.lazy_root_v)? {
            self.b.brif(is_root, from_root_bb, &[], from_edge_bb, &[]);
        } else {
            self.b.jump(from_edge_bb, &[]);
        }

        self.b.switch_to_block(from_root_bb);
        let rp = self.project_field_any(lazy_p, il.lazy_ty, il.lazy_root_v, 0, expr)?;
        let raddr = self.place_addr(rp, il.root_ty, expr)?;
        let rnode = self.b.load(Type::Ptr, MemFlags::aligned(8), raddr, il.root_node_off as i32);
        let rheight = self.b.load(Type::I64, MemFlags::aligned(8), raddr, il.root_height_off as i32);
        if is_back {
            let leaf = self.btree_last_leaf(rnode, rheight, &il.bt);
            let llen = self.btree_load_len(leaf, &il.bt);
            self.b.def_var(node_var, leaf);
            self.b.def_var(idx_var, llen);
        } else {
            let leaf = self.btree_first_leaf(rnode, rheight, &il.bt);
            self.b.def_var(node_var, leaf);
            self.b.def_var(idx_var, zero64);
        }
        self.b.def_var(h_var, zero64);
        self.b.jump(ascend_bb, &[]);

        self.b.switch_to_block(from_edge_bb);
        let ep = self.project_field_any(lazy_p, il.lazy_ty, il.lazy_edge_v, 0, expr)?;
        let eaddr = self.place_addr(ep, il.edge_ty, expr)?;
        let enode = self.b.load(Type::Ptr, MemFlags::aligned(8), eaddr, il.edge_node_off as i32);
        let eheight = self.b.load(Type::I64, MemFlags::aligned(8), eaddr, il.edge_height_off as i32);
        let eidx = self.b.load(Type::I64, MemFlags::aligned(8), eaddr, il.edge_idx_off as i32);
        self.b.def_var(node_var, enode);
        self.b.def_var(h_var, eheight);
        self.b.def_var(idx_var, eidx);
        self.b.jump(ascend_bb, &[]);

        self.b.switch_to_block(ascend_bb);
        let cur = self.b.use_var(node_var);
        let idx = self.b.use_var(idx_var);
        let has_kv = if is_back {
            self.b.icmp(IntCC::Ugt, idx, zero64)
        } else {
            let nlen = self.btree_load_len(cur, &il.bt);
            self.b.icmp(IntCC::Ult, idx, nlen)
        };
        self.b.brif(has_kv, yield_bb, &[], up_bb, &[]);

        self.b.switch_to_block(up_bb);
        let cur_u = self.b.use_var(node_var);
        let h_u = self.b.use_var(h_var);
        let p = self.btree_load_parent(cur_u, &il.bt);
        let pi = self.btree_load_parent_idx(cur_u, &il.bt);
        let is_int = self.b.icmp(IntCC::Ne, h_u, zero64);
        self.btree_dealloc_node(dealloc_fn, cur_u, is_int, &il.bt);
        let nh = self.b.binary(BinaryOp::Iadd, h_u, one64);
        self.b.def_var(node_var, p);
        self.b.def_var(idx_var, pi);
        self.b.def_var(h_var, nh);
        self.b.jump(ascend_bb, &[]);

        self.b.switch_to_block(yield_bb);
        let kv_node = self.b.use_var(node_var);
        let kv_h = self.b.use_var(h_var);
        let raw_idx = self.b.use_var(idx_var);
        let kv_idx = if is_back {
            self.b.binary(BinaryOp::Isub, raw_idx, one64)
        } else {
            raw_idx
        };
        let kp = self.btree_elem_ptr(kv_node, il.bt.keys_off, il.bt.k_size, kv_idx);
        let vp = self.btree_elem_ptr(kv_node, il.bt.vals_off, il.bt.v_size, kv_idx);

        let next_node_var = self.b.declare_var(Type::Ptr);
        let next_idx_var = self.b.declare_var(Type::I64);
        let is_leaf = self.b.icmp(IntCC::Eq, kv_h, zero64);
        let leaf_next_bb = self.b.create_block();
        let int_next_bb = self.b.create_block();
        let store_edge_bb = self.b.create_block();
        self.b.brif(is_leaf, leaf_next_bb, &[], int_next_bb, &[]);

        self.b.switch_to_block(leaf_next_bb);
        self.b.def_var(next_node_var, kv_node);
        let lnext_idx = if is_back {
            kv_idx
        } else {
            self.b.binary(BinaryOp::Iadd, kv_idx, one64)
        };
        self.b.def_var(next_idx_var, lnext_idx);
        self.b.jump(store_edge_bb, &[]);

        self.b.switch_to_block(int_next_bb);
        let down_h = self.b.binary(BinaryOp::Isub, kv_h, one64);
        if is_back {
            let child = self.btree_load_edge(kv_node, kv_idx, &il.bt);
            let leaf = self.btree_last_leaf(child, down_h, &il.bt);
            let llen = self.btree_load_len(leaf, &il.bt);
            self.b.def_var(next_node_var, leaf);
            self.b.def_var(next_idx_var, llen);
        } else {
            let edge_i = self.b.binary(BinaryOp::Iadd, kv_idx, one64);
            let child = self.btree_load_edge(kv_node, edge_i, &il.bt);
            let leaf = self.btree_first_leaf(child, down_h, &il.bt);
            self.b.def_var(next_node_var, leaf);
            self.b.def_var(next_idx_var, zero64);
        }
        self.b.jump(store_edge_bb, &[]);

        self.b.switch_to_block(store_edge_bb);
        let nn = self.b.use_var(next_node_var);
        let ni = self.b.use_var(next_idx_var);
        self.btree_store_iter_edge(iter_ptr, opt_off, opt_ty, il, nn, zero64, ni)?;
        Ok(Some((kp, vp)))
    }

    pub(super) fn emit_btree_iter_step(
        &mut self,
        iter_ptr: Value,
        il: &BTreeIterLayout,
        is_back: bool,
        ret_ty: Ty,
        expr: u32,
    ) -> R<Option<V>> {
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(ret_ty)) {
            return Ok(None);
        }
        let opt_def = self.world.tys.a(ret_ty);
        let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
            return Ok(None);
        };
        let Some(none_v) = self.adt_variant_by_name(opt_def, "None") else {
            return Ok(None);
        };
        let Some(&item_ty) = self.world.tys.args_of(ret_ty).first() else {
            return Ok(None);
        };
        let is_dying = matches!(
            il.kind,
            BTreeIterKind::MapInto | BTreeIterKind::IntoKeys | BTreeIterKind::IntoValues | BTreeIterKind::SetInto
        );
        if is_dying && self.alloc_import("__rust_dealloc").is_none() {
            return Ok(None);
        }
        if matches!(il.kind, BTreeIterKind::MapRef | BTreeIterKind::MapMut | BTreeIterKind::MapInto)
            && (self.world.tys.kind(item_ty) != K::Tuple || self.world.tys.args_of(item_ty).len() != 2)
        {
            return Ok(None);
        }
        let len = self.b.load(Type::I64, MemFlags::aligned(8), iter_ptr, il.length_off as i32);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let is_empty = self.b.icmp(IntCC::Eq, len, zero64);

        let dest = self.dest(ret_ty)?;
        let empty_bb = self.b.create_block();
        let step_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(is_empty, empty_bb, &[], step_bb, &[]);

        self.b.switch_to_block(empty_bb);
        if is_dying {
            self.emit_btree_deallocating_end(iter_ptr, il, expr)?;
        }
        let nv = self.construct(ret_ty, none_v, &[])?;
        if let Some(d) = dest {
            self.store(d, nv, ret_ty)?;
        }
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(step_bb);
        let new_len = self.b.binary(BinaryOp::Isub, len, one64);
        self.b.store(MemFlags::aligned(8), new_len, iter_ptr, il.length_off as i32);
        let (kp, vp) = if is_dying {
            let Some(pair) = self.emit_btree_dying_advance(iter_ptr, il, is_back, expr)? else {
                return Ok(None);
            };
            pair
        } else {
            let (opt_off, opt_ty) = if is_back {
                (il.back_opt_off, il.back_opt_ty)
            } else {
                (il.front_opt_off, il.front_opt_ty)
            };
            let opt_addr = self.ptr_add(iter_ptr, opt_off);
            let opt_place = Place::Mem(opt_addr, None);
            let lazy_place = self.project_field_any(opt_place, opt_ty, il.opt_some_v, 0, expr)?;
            let root_bb = self.b.create_block();
            let edge_bb = self.b.create_block();
            let advance_bb = self.b.create_block();
            let node_var = self.b.declare_var(Type::Ptr);
            let idx_var = self.b.declare_var(Type::I64);
            if let Some(is_root) = self.variant_test(lazy_place, il.lazy_ty, il.lazy_root_v)? {
                self.b.brif(is_root, root_bb, &[], edge_bb, &[]);
            } else {
                self.b.jump(edge_bb, &[]);
            }

            self.b.switch_to_block(root_bb);
            let r_place = self.project_field_any(lazy_place, il.lazy_ty, il.lazy_root_v, 0, expr)?;
            let r_addr = self.place_addr(r_place, il.root_ty, expr)?;
            let r_node = self.b.load(Type::Ptr, MemFlags::aligned(8), r_addr, il.root_node_off as i32);
            let r_height = self.b.load(Type::I64, MemFlags::aligned(8), r_addr, il.root_height_off as i32);
            if is_back {
                let bl = self.btree_last_leaf(r_node, r_height, &il.bt);
                let blen = self.btree_load_len(bl, &il.bt);
                self.b.def_var(node_var, bl);
                self.b.def_var(idx_var, blen);
            } else {
                let fl = self.btree_first_leaf(r_node, r_height, &il.bt);
                self.b.def_var(node_var, fl);
                self.b.def_var(idx_var, zero64);
            }
            self.b.jump(advance_bb, &[]);

            self.b.switch_to_block(edge_bb);
            let e_place = self.project_field_any(lazy_place, il.lazy_ty, il.lazy_edge_v, 0, expr)?;
            let e_addr = self.place_addr(e_place, il.edge_ty, expr)?;
            let e_node = self.b.load(Type::Ptr, MemFlags::aligned(8), e_addr, il.edge_node_off as i32);
            let e_idx = self.b.load(Type::I64, MemFlags::aligned(8), e_addr, il.edge_idx_off as i32);
            self.b.def_var(node_var, e_node);
            self.b.def_var(idx_var, e_idx);
            self.b.jump(advance_bb, &[]);

            self.b.switch_to_block(advance_bb);
            let pair = if is_back {
                self.btree_advance_back(node_var, idx_var, &il.bt)
            } else {
                self.btree_advance_front(node_var, idx_var, &il.bt)
            };
            let next_node = self.b.use_var(node_var);
            let next_idx = self.b.use_var(idx_var);
            self.btree_store_iter_edge(iter_ptr, opt_off, opt_ty, il, next_node, zero64, next_idx)?;
            pair
        };

        let item_val = match il.kind {
            BTreeIterKind::MapRef | BTreeIterKind::MapMut => {
                if self.world.tys.kind(item_ty) != K::Tuple || self.world.tys.args_of(item_ty).len() != 2 {
                    return Ok(None);
                }
                let tup_lay = self.lay(item_ty)?;
                let tup_slot = self.slot(tup_lay.size.max(1), tup_lay.align.max(1))?;
                self.b.store(MemFlags::aligned(8), kp, tup_slot, tup_lay.offsets[0] as i32);
                self.b.store(MemFlags::aligned(8), vp, tup_slot, tup_lay.offsets[1] as i32);
                self.canonical_owned(tup_slot, item_ty)?
            }
            BTreeIterKind::Keys | BTreeIterKind::SetRef => V::Scalar(kp),
            BTreeIterKind::Values | BTreeIterKind::ValuesMut => V::Scalar(vp),
            BTreeIterKind::MapInto => {
                if self.world.tys.kind(item_ty) != K::Tuple || self.world.tys.args_of(item_ty).len() != 2 {
                    return Ok(None);
                }
                let kv = self.read(Place::Mem(kp, None), il.bt.k_ty)?;
                let vv = self.read(Place::Mem(vp, None), il.bt.v_ty)?;
                let tup_lay = self.lay(item_ty)?;
                if tup_lay.size == 0 {
                    V::Zst
                } else {
                    let tup_slot = self.slot(tup_lay.size, tup_lay.align.max(1))?;
                    let p0 = self.ptr_add(tup_slot, tup_lay.offsets[0]);
                    self.store(Place::Mem(p0, None), kv, il.bt.k_ty)?;
                    let p1 = self.ptr_add(tup_slot, tup_lay.offsets[1]);
                    self.store(Place::Mem(p1, None), vv, il.bt.v_ty)?;
                    self.canonical_owned(tup_slot, item_ty)?
                }
            }
            BTreeIterKind::IntoKeys => {
                let kv = self.read(Place::Mem(kp, None), il.bt.k_ty)?;
                if self.needs_drop(il.bt.v_ty)? {
                    self.drop_glue(vp, il.bt.v_ty, None)?;
                }
                kv
            }
            BTreeIterKind::IntoValues => {
                let vv = self.read(Place::Mem(vp, None), il.bt.v_ty)?;
                if self.needs_drop(il.bt.k_ty)? {
                    self.drop_glue(kp, il.bt.k_ty, None)?;
                }
                vv
            }
            BTreeIterKind::SetInto => self.read(Place::Mem(kp, None), il.bt.k_ty)?,
        };
        let sv = self.construct(ret_ty, some_v, &[item_val])?;
        if let Some(d) = dest {
            self.store(d, sv, ret_ty)?;
        }
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    pub(super) fn emit_btree_range_step(
        &mut self,
        range_ptr: Value,
        rl: &BTreeRangeLayout,
        is_back: bool,
        ret_ty: Ty,
        _expr: u32,
    ) -> R<Option<V>> {
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(ret_ty)) {
            return Ok(None);
        }
        let opt_def = self.world.tys.a(ret_ty);
        let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
            return Ok(None);
        };
        let Some(none_v) = self.adt_variant_by_name(opt_def, "None") else {
            return Ok(None);
        };
        let Some(&tuple_ty) = self.world.tys.args_of(ret_ty).first() else {
            return Ok(None);
        };
        if rl.is_set {
            if !self.world.tys.kind(tuple_ty).is_ref() {
                return Ok(None);
            }
        } else if self.world.tys.kind(tuple_ty) != K::Tuple || self.world.tys.args_of(tuple_ty).len() != 2 {
            return Ok(None);
        }

        let f_node = self.b.load(Type::Ptr, MemFlags::aligned(8), range_ptr, rl.front_node_off as i32);
        let f_idx = self.b.load(Type::I64, MemFlags::aligned(8), range_ptr, rl.front_idx_off as i32);
        let b_node = self.b.load(Type::Ptr, MemFlags::aligned(8), range_ptr, rl.back_node_off as i32);
        let b_idx = self.b.load(Type::I64, MemFlags::aligned(8), range_ptr, rl.back_idx_off as i32);

        let null_p = self.b.iconst(Type::Ptr, 0);
        let is_null = self.b.icmp(IntCC::Eq, f_node, null_p);
        let same_node = self.b.icmp(IntCC::Eq, f_node, b_node);
        let same_idx = self.b.icmp(IntCC::Eq, f_idx, b_idx);
        let same_edge = self.b.binary(BinaryOp::Band, same_node, same_idx);
        let is_empty = self.b.binary(BinaryOp::Bor, is_null, same_edge);

        let dest = self.dest(ret_ty)?;
        let empty_bb = self.b.create_block();
        let step_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(is_empty, empty_bb, &[], step_bb, &[]);

        self.b.switch_to_block(empty_bb);
        let nv = self.construct(ret_ty, none_v, &[])?;
        if let Some(d) = dest {
            self.store(d, nv, ret_ty)?;
        }
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(step_bb);
        let node_var = self.b.declare_var(Type::Ptr);
        let idx_var = self.b.declare_var(Type::I64);
        let (kp, vp) = if is_back {
            self.b.def_var(node_var, b_node);
            self.b.def_var(idx_var, b_idx);
            let pair = self.btree_advance_back(node_var, idx_var, &rl.bt);
            let nb_node = self.b.use_var(node_var);
            let nb_idx = self.b.use_var(idx_var);
            self.b.store(MemFlags::aligned(8), nb_node, range_ptr, rl.back_node_off as i32);
            self.b.store(MemFlags::aligned(8), nb_idx, range_ptr, rl.back_idx_off as i32);
            pair
        } else {
            self.b.def_var(node_var, f_node);
            self.b.def_var(idx_var, f_idx);
            let pair = self.btree_advance_front(node_var, idx_var, &rl.bt);
            let nf_node = self.b.use_var(node_var);
            let nf_idx = self.b.use_var(idx_var);
            self.b.store(MemFlags::aligned(8), nf_node, range_ptr, rl.front_node_off as i32);
            self.b.store(MemFlags::aligned(8), nf_idx, range_ptr, rl.front_idx_off as i32);
            pair
        };
        let tup_val = if rl.is_set {
            V::Scalar(kp)
        } else {
            let tup_lay = self.lay(tuple_ty)?;
            let tup_slot = self.slot(tup_lay.size.max(1), tup_lay.align.max(1))?;
            self.b.store(MemFlags::aligned(8), kp, tup_slot, tup_lay.offsets[0] as i32);
            self.b.store(MemFlags::aligned(8), vp, tup_slot, tup_lay.offsets[1] as i32);
            self.canonical_owned(tup_slot, tuple_ty)?
        };
        let sv = self.construct(ret_ty, some_v, &[tup_val])?;
        if let Some(d) = dest {
            self.store(d, sv, ret_ty)?;
        }
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    pub(super) fn try_lower_btree_default(&mut self, ty: Ty, _expr: u32) -> R<Option<V>> {
        if let Some(bt) = self.btree_map_layout(ty)? {
            let lay = self.lay(ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            let null_p = self.b.iconst(Type::Ptr, 0);
            let zero64 = self.b.iconst(Type::I64, 0);
            self.b.store(MemFlags::aligned(8), null_p, slot, bt.root_node_off as i32);
            self.btree_store_opt_tag(slot, bt.root_tag, false);
            self.b.store(MemFlags::aligned(8), zero64, slot, bt.root_height_off as i32);
            self.b.store(MemFlags::aligned(8), zero64, slot, bt.length_off as i32);
            return self.canonical_owned(slot, ty).map(Some);
        }
        if let Some((map_off, _, bt)) = self.btree_set_layout(ty)? {
            let lay = self.lay(ty)?;
            let slot = self.slot(lay.size.max(1), lay.align.max(1))?;
            let mp = self.ptr_add(slot, map_off);
            let null_p = self.b.iconst(Type::Ptr, 0);
            let zero64 = self.b.iconst(Type::I64, 0);
            self.b.store(MemFlags::aligned(8), null_p, mp, bt.root_node_off as i32);
            self.btree_store_opt_tag(mp, bt.root_tag, false);
            self.b.store(MemFlags::aligned(8), zero64, mp, bt.root_height_off as i32);
            self.b.store(MemFlags::aligned(8), zero64, mp, bt.length_off as i32);
            return self.canonical_owned(slot, ty).map(Some);
        }
        Ok(None)
    }

    pub(super) fn try_btree_from_array(&mut self, array: V, src: Ty, dst: Ty, bt: &BTreeLayout, expr: u32) -> R<Option<V>> {
        let item = self.world.tys.inner(src);
        if self.world.tys.kind(item) != K::Tuple || self.world.tys.args_of(item) != [bt.k_ty, bt.v_ty] {
            return Ok(None);
        }
        let len = self.world.tys.b(src);
        if len == 0 {
            return self.try_lower_btree_default(dst, expr);
        }
        let key_ref = self.world.tys.reference(bt.k_ty, false);
        if self.alloc_import("__rust_alloc").is_none() || !self.btree_can_cmp_key(bt.k_ty, key_ref)? {
            return Ok(None);
        }
        let Some(empty) = self.try_lower_btree_default(dst, expr)? else {
            return Ok(None);
        };
        let map_place = self.spill(empty, dst)?;
        let map = self.place_addr(map_place, dst, expr)?;
        let source = self.spill(array, src)?;
        let base = self.place_addr(source, src, expr)?;
        let stride = self.lay(item)?.size;
        let body = self.b.create_block();
        let done = self.b.create_block();
        let index = self.b.append_block_param(body, Type::I64);
        let zero = self.b.iconst(Type::I64, 0);
        self.b.jump(body, &[zero]);
        self.b.switch_to_block(body);
        let pair = Place::Mem(self.btree_elem_ptr(base, 0, stride, index), None);
        let kp = self.project_field_any(pair, item, NONE, 0, expr)?;
        let vp = self.project_field_any(pair, item, NONE, 1, expr)?;
        let key = self.read(kp, bt.k_ty)?;
        let value = self.read(vp, bt.v_ty)?;
        self.emit_btree_insert_raw(map, bt, key, value, BTreeInsert::ReplaceEntry, expr)?
            .ok_or(Error::Unsupported("BTreeMap array insertion", expr))?;
        if !self.dead() {
            let one = self.b.iconst(Type::I64, 1);
            let end = self.b.iconst(Type::I64, len as u128);
            let next = self.b.binary(BinaryOp::Iadd, index, one);
            let more = self.b.icmp(IntCC::Ult, next, end);
            self.b.brif(more, body, &[next], done, &[]);
        }
        self.b.switch_to_block(done);
        self.canonical_owned(map, dst).map(Some)
    }

    pub(super) fn try_lower_btree_call(&mut self, def: u32, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        let name = self.world.name(def);
        if name == "new" && values.is_empty() {
            return self.try_lower_btree_default(ret_ty, expr);
        }
        if name == "from_iter"
            && values.len() == 1
            && self.btree_set_layout(ret_ty)?.is_some()
            && let Some(tr) = self
                .world
                .path_def("core::iter::traits::collect::Extend")
                .or_else(|| self.world.prelude_def("Extend", true))
            && let Some(extend) = self.world.trait_method(tr, "extend")
            && let Some(empty) = self.try_lower_btree_default(ret_ty, expr)?
        {
            let place = self.spill(empty, ret_ty)?;
            let ptr = self.place_addr(place, ret_ty, expr)?;
            let reference = self.world.tys.reference(ret_ty, true);
            if self
                .try_lower_btree_method(extend, &[(V::Scalar(ptr), reference), values[0]], Tys::UNIT, expr)?
                .is_some()
            {
                return self.read(place, ret_ty).map(Some);
            }
        }
        Ok(None)
    }

    pub(super) fn try_lower_btree_index(
        &mut self,
        base_place: Place,
        base_ty: Ty,
        index: V,
        index_ty: Ty,
        output: Ty,
        expr: u32,
    ) -> R<Option<Place>> {
        let Some(bt) = self.btree_map_layout(base_ty)? else {
            return Ok(None);
        };
        if output != bt.v_ty {
            return Ok(None);
        }
        let map_ptr = self.place_addr(base_place, base_ty, expr)?;
        let Some((found, node, idx, _)) = self.emit_btree_find(map_ptr, &bt, index, index_ty, expr)? else {
            return Ok(None);
        };
        let ok_bb = self.b.create_block();
        let bad_bb = self.b.create_block();
        self.b.brif(found, ok_bb, &[], bad_bb, &[]);
        self.b.switch_to_block(bad_bb);
        self.b.set_cold(bad_bb);
        self.emit_panic_msg(None, "no entry found for key", expr)?;
        self.b.switch_to_block(ok_bb);
        if bt.v_size == 0 {
            return Ok(Some(Place::Zst));
        }
        let vp = self.btree_elem_ptr(node, bt.vals_off, bt.v_size, idx);
        Ok(Some(Place::Mem(vp, None)))
    }

    fn emit_btree_clear(&mut self, map_ptr: Value, bt: &BTreeLayout, state: &mut super::stdlib::DropState) -> R<bool> {
        self.emit_btree_clear_opts(map_ptr, bt, state, true)
    }

    fn emit_btree_clear_opts(
        &mut self,
        map_ptr: Value,
        bt: &BTreeLayout,
        state: &mut super::stdlib::DropState,
        drop_elems: bool,
    ) -> R<bool> {
        let Some(dealloc_fn) = self.alloc_import("__rust_dealloc") else {
            return Ok(false);
        };
        let root = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, bt.root_node_off as i32);
        let height = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.root_height_off as i32);
        let null_p = self.b.iconst(Type::Ptr, 0);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let zero8 = self.b.iconst(Type::I8, 0);
        let one8 = self.b.iconst(Type::I8, 1);

        let has_root = self.b.icmp(IntCC::Ne, root, null_p);
        let work_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(has_root, work_bb, &[], done_bb, &[]);

        self.b.switch_to_block(work_bb);
        let cur_var = self.b.declare_var(Type::Ptr);
        let h_var = self.b.declare_var(Type::I64);
        let first = self.btree_first_leaf(root, height, bt);
        self.b.def_var(cur_var, first);
        self.b.def_var(h_var, zero64);

        let drop_leaf_bb = self.b.create_block();
        let ascend_bb = self.b.create_block();
        self.b.jump(drop_leaf_bb, &[]);

        self.b.switch_to_block(drop_leaf_bb);
        let leaf = self.b.use_var(cur_var);
        let need_dk = drop_elems && self.needs_drop(bt.k_ty)?;
        let need_dv = drop_elems && self.needs_drop(bt.v_ty)?;
        if need_dk || need_dv {
            let llen = self.btree_load_len(leaf, bt);
            let li_var = self.b.declare_var(Type::I64);
            self.b.def_var(li_var, zero64);
            let lh = self.b.create_block();
            let lb = self.b.create_block();
            let le = self.b.create_block();
            self.b.jump(lh, &[]);
            self.b.switch_to_block(lh);
            let li = self.b.use_var(li_var);
            let more = self.b.icmp(IntCC::Ult, li, llen);
            self.b.brif(more, lb, &[], le, &[]);
            self.b.switch_to_block(lb);
            if need_dk {
                let kp = self.btree_elem_ptr(leaf, bt.keys_off, bt.k_size, li);
                state.depth += 1;
                self.drop_glue_depth(kp, bt.k_ty, state)?;
                state.depth -= 1;
            }
            if need_dv && !self.dead() {
                let vp = self.btree_elem_ptr(leaf, bt.vals_off, bt.v_size, li);
                state.depth += 1;
                self.drop_glue_depth(vp, bt.v_ty, state)?;
                state.depth -= 1;
            }
            if !self.dead() {
                let nli = self.b.binary(BinaryOp::Iadd, li, one64);
                self.b.def_var(li_var, nli);
                self.b.jump(lh, &[]);
            }
            self.b.switch_to_block(le);
        }
        let lp = self.btree_load_parent(leaf, bt);
        let lpi = self.btree_load_parent_idx(leaf, bt);
        self.btree_dealloc_node(dealloc_fn, leaf, zero8, bt);
        let asc_p_var = self.b.declare_var(Type::Ptr);
        let asc_pi_var = self.b.declare_var(Type::I64);
        self.b.def_var(asc_p_var, lp);
        self.b.def_var(asc_pi_var, lpi);
        self.b.def_var(h_var, one64);
        self.b.jump(ascend_bb, &[]);

        self.b.switch_to_block(ascend_bb);
        let p = self.b.use_var(asc_p_var);
        let pi = self.b.use_var(asc_pi_var);
        let ph = self.b.use_var(h_var);
        let p_is_null = self.b.icmp(IntCC::Eq, p, null_p);
        let p_check_bb = self.b.create_block();
        self.b.brif(p_is_null, done_bb, &[], p_check_bb, &[]);

        self.b.switch_to_block(p_check_bb);
        let plen = self.btree_load_len(p, bt);
        let has_kv = self.b.icmp(IntCC::Ult, pi, plen);
        let p_descend_bb = self.b.create_block();
        let p_free_bb = self.b.create_block();
        self.b.brif(has_kv, p_descend_bb, &[], p_free_bb, &[]);

        self.b.switch_to_block(p_descend_bb);
        if need_dk {
            let pkp = self.btree_elem_ptr(p, bt.keys_off, bt.k_size, pi);
            state.depth += 1;
            self.drop_glue_depth(pkp, bt.k_ty, state)?;
            state.depth -= 1;
        }
        if need_dv && !self.dead() {
            let pvp = self.btree_elem_ptr(p, bt.vals_off, bt.v_size, pi);
            state.depth += 1;
            self.drop_glue_depth(pvp, bt.v_ty, state)?;
            state.depth -= 1;
        }
        if !self.dead() {
            let pi_p1 = self.b.binary(BinaryOp::Iadd, pi, one64);
            let rchild = self.btree_load_edge(p, pi_p1, bt);
            let down_h = self.b.binary(BinaryOp::Isub, ph, one64);
            let next_leaf = self.btree_first_leaf(rchild, down_h, bt);
            self.b.def_var(cur_var, next_leaf);
            self.b.def_var(h_var, zero64);
            self.b.jump(drop_leaf_bb, &[]);
        }

        self.b.switch_to_block(p_free_bb);
        let gp = self.btree_load_parent(p, bt);
        let gpi = self.btree_load_parent_idx(p, bt);
        self.btree_dealloc_node(dealloc_fn, p, one8, bt);
        let next_ph = self.b.binary(BinaryOp::Iadd, ph, one64);
        self.b.def_var(asc_p_var, gp);
        self.b.def_var(asc_pi_var, gpi);
        self.b.def_var(h_var, next_ph);
        self.b.jump(ascend_bb, &[]);

        self.b.switch_to_block(done_bb);
        self.b.store(MemFlags::aligned(8), null_p, map_ptr, bt.root_node_off as i32);
        self.btree_store_opt_tag(map_ptr, bt.root_tag, false);
        self.b.store(MemFlags::aligned(8), zero64, map_ptr, bt.root_height_off as i32);
        self.b.store(MemFlags::aligned(8), zero64, map_ptr, bt.length_off as i32);
        Ok(true)
    }

    fn emit_btree_into_iter_drop(&mut self, iter_ptr: Value, il: &BTreeIterLayout, state: &mut super::stdlib::DropState) -> R<bool> {
        if self.alloc_import("__rust_dealloc").is_none() {
            return Ok(false);
        }
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let need_dk = self.needs_drop(il.bt.k_ty)?;
        let need_dv = matches!(
            il.kind,
            BTreeIterKind::MapInto | BTreeIterKind::IntoKeys | BTreeIterKind::IntoValues
        ) && self.needs_drop(il.bt.v_ty)?;
        let hdr = self.b.create_block();
        let body = self.b.create_block();
        let end_bb = self.b.create_block();
        self.b.jump(hdr, &[]);

        self.b.switch_to_block(hdr);
        let len = self.b.load(Type::I64, MemFlags::aligned(8), iter_ptr, il.length_off as i32);
        let has = self.b.icmp(IntCC::Ne, len, zero64);
        self.b.brif(has, body, &[], end_bb, &[]);

        self.b.switch_to_block(body);
        let nlen = self.b.binary(BinaryOp::Isub, len, one64);
        self.b.store(MemFlags::aligned(8), nlen, iter_ptr, il.length_off as i32);
        let Some((kp, vp)) = self.emit_btree_dying_advance(iter_ptr, il, false, NONE)? else {
            return Ok(false);
        };
        if need_dk {
            state.depth += 1;
            self.drop_glue_depth(kp, il.bt.k_ty, state)?;
            state.depth -= 1;
        }
        if need_dv && !self.dead() {
            state.depth += 1;
            self.drop_glue_depth(vp, il.bt.v_ty, state)?;
            state.depth -= 1;
        }
        if !self.dead() {
            self.b.jump(hdr, &[]);
        }

        self.b.switch_to_block(end_bb);
        self.emit_btree_deallocating_end(iter_ptr, il, NONE)?;
        Ok(true)
    }

    pub(super) fn try_drop_btree(&mut self, addr: Value, ty: Ty, _def: u32, state: &mut super::stdlib::DropState) -> R<bool> {
        if let Some(bt) = self.btree_map_layout(ty)? {
            return self.emit_btree_clear(addr, &bt, state);
        }
        if let Some((map_off, _, bt)) = self.btree_set_layout(ty)? {
            let mp = self.ptr_add(addr, map_off);
            return self.emit_btree_clear(mp, &bt, state);
        }
        if let Some(il) = self.btree_iter_layout(ty)?
            && matches!(
                il.kind,
                BTreeIterKind::MapInto | BTreeIterKind::IntoKeys | BTreeIterKind::IntoValues | BTreeIterKind::SetInto
            )
        {
            return self.emit_btree_into_iter_drop(addr, &il, state);
        }
        Ok(false)
    }

    pub(super) fn try_lower_btree_clone(&mut self, ptr: Value, ty: Ty, clone_def: u32, expr: u32) -> R<Option<V>> {
        if let Some(v) = self.try_lower_iter_adapter_clone(ptr, ty, clone_def, expr)? {
            return Ok(Some(v));
        }
        let (src_map_ptr, dst_ty, bt, map_off) = if let Some(bt) = self.btree_map_layout(ty)? {
            (ptr, ty, bt, 0u64)
        } else if let Some((mo, _, bt)) = self.btree_set_layout(ty)? {
            (self.ptr_add(ptr, mo), ty, bt, mo)
        } else {
            return Ok(None);
        };
        let Some(opt_def) = self.world.prelude_def("Option", true) else {
            return Ok(None);
        };
        let opt_v_ty = self.world.tys.adt(opt_def, &[bt.v_ty]);
        if !self.btree_can_cmp_key(bt.k_ty, bt.k_ty)? || self.alloc_import("__rust_alloc").is_none() {
            return Ok(None);
        }

        let lay = self.lay(dst_ty)?;
        let out_slot = self.slot(lay.size.max(1), lay.align.max(1))?;
        let dst_map_ptr = self.ptr_add(out_slot, map_off);
        let null_p = self.b.iconst(Type::Ptr, 0);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        self.b.store(MemFlags::aligned(8), null_p, dst_map_ptr, bt.root_node_off as i32);
        self.btree_store_opt_tag(dst_map_ptr, bt.root_tag, false);
        self.b.store(MemFlags::aligned(8), zero64, dst_map_ptr, bt.root_height_off as i32);
        self.b.store(MemFlags::aligned(8), zero64, dst_map_ptr, bt.length_off as i32);

        let total = self.b.load(Type::I64, MemFlags::aligned(8), src_map_ptr, bt.length_off as i32);
        let has_elems = self.b.icmp(IntCC::Ugt, total, zero64);
        let loop_init = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(has_elems, loop_init, &[], done_bb, &[]);

        self.b.switch_to_block(loop_init);
        let src_root = self.b.load(Type::Ptr, MemFlags::aligned(8), src_map_ptr, bt.root_node_off as i32);
        let src_h = self.b.load(Type::I64, MemFlags::aligned(8), src_map_ptr, bt.root_height_off as i32);
        let first = self.btree_first_leaf(src_root, src_h, &bt);
        let node_var = self.b.declare_var(Type::Ptr);
        let idx_var = self.b.declare_var(Type::I64);
        let rem_var = self.b.declare_var(Type::I64);
        self.b.def_var(node_var, first);
        self.b.def_var(idx_var, zero64);
        self.b.def_var(rem_var, total);

        let head = self.b.create_block();
        let body = self.b.create_block();
        self.b.jump(head, &[]);

        self.b.switch_to_block(head);
        let rem = self.b.use_var(rem_var);
        let more = self.b.icmp(IntCC::Ugt, rem, zero64);
        self.b.brif(more, body, &[], done_bb, &[]);

        self.b.switch_to_block(body);
        let (kp, vp) = self.btree_advance_front(node_var, idx_var, &bt);
        let ck = self.lower_clone_value(kp, bt.k_ty, clone_def, expr)?;
        if self.dead() {
            self.b.switch_to_block(done_bb);
            return self.canonical_owned(out_slot, dst_ty).map(Some);
        }
        let cv = if bt.v_size == 0 {
            V::Zst
        } else {
            self.lower_clone_value(vp, bt.v_ty, clone_def, expr)?
        };
        if self.dead() {
            self.b.switch_to_block(done_bb);
            return self.canonical_owned(out_slot, dst_ty).map(Some);
        }
        if self.emit_btree_insert(dst_map_ptr, &bt, ck, cv, opt_v_ty, expr)?.is_none() {
            return Ok(None);
        }
        if !self.dead() {
            let nrem = self.b.binary(BinaryOp::Isub, rem, one64);
            self.b.def_var(rem_var, nrem);
            self.b.jump(head, &[]);
        }

        self.b.switch_to_block(done_bb);
        self.canonical_owned(out_slot, dst_ty).map(Some)
    }

    pub(super) fn try_lower_btree_comparison(
        &mut self,
        (lval, lty): (V, Ty),
        (rval, rty): (V, Ty),
        comparison: BTreeComparison,
        expr: u32,
    ) -> R<Option<V>> {
        let li = self.world.tys.inner(lty);
        let ri = self.world.tys.inner(rty);
        if li != ri {
            return Ok(None);
        }
        let (bt, map_off, is_set) = if let Some(bt) = self.btree_map_layout(li)? {
            (bt, 0u64, false)
        } else if let Some((mo, _, bt)) = self.btree_set_layout(li)? {
            (bt, mo, true)
        } else {
            return Ok(None);
        };
        let lbase = self.scalar(lval, lty)?;
        let lp = self.ptr_add(lbase, map_off);
        let rbase = self.scalar(rval, rty)?;
        let rp = self.ptr_add(rbase, map_off);
        let llen = self.b.load(Type::I64, MemFlags::aligned(8), lp, bt.length_off as i32);
        let rlen = self.b.load(Type::I64, MemFlags::aligned(8), rp, bt.length_off as i32);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let zero8 = self.b.iconst(Type::I8, 0);
        let one8 = self.b.iconst(Type::I8, 1);

        let result = self.b.declare_var(Type::I8);
        let loop_init = self.b.create_block();
        let prefix = self.b.create_block();
        let done_bb = self.b.create_block();
        let (common, prefix_result) = match comparison {
            BTreeComparison::Equal { .. } => {
                self.b.def_var(result, zero8);
                let same_len = self.b.icmp(IntCC::Eq, llen, rlen);
                let check_empty = self.b.create_block();
                self.b.brif(same_len, check_empty, &[], done_bb, &[]);
                self.b.switch_to_block(check_empty);
                (llen, one8)
            }
            BTreeComparison::Order(_) => {
                let less = self.b.icmp(IntCC::Ult, llen, rlen);
                let common = self.b.select(less, llen, rlen);
                let greater = self.b.icmp(IntCC::Ugt, llen, rlen);
                let minus_one = self.b.iconst(Type::I8, u8::MAX.into());
                let ge = self.b.select(greater, one8, zero8);
                let len_cmp = self.b.select(less, minus_one, ge);
                (common, len_cmp)
            }
        };
        let empty = self.b.icmp(IntCC::Eq, common, zero64);
        self.b.brif(empty, prefix, &[], loop_init, &[]);

        self.b.switch_to_block(loop_init);
        let lroot = self.b.load(Type::Ptr, MemFlags::aligned(8), lp, bt.root_node_off as i32);
        let lh = self.b.load(Type::I64, MemFlags::aligned(8), lp, bt.root_height_off as i32);
        let rroot = self.b.load(Type::Ptr, MemFlags::aligned(8), rp, bt.root_node_off as i32);
        let rh = self.b.load(Type::I64, MemFlags::aligned(8), rp, bt.root_height_off as i32);
        let lfirst = self.btree_first_leaf(lroot, lh, &bt);
        let rfirst = self.btree_first_leaf(rroot, rh, &bt);

        let lnode_v = self.b.declare_var(Type::Ptr);
        let lidx_v = self.b.declare_var(Type::I64);
        let rnode_v = self.b.declare_var(Type::Ptr);
        let ridx_v = self.b.declare_var(Type::I64);
        let rem_v = self.b.declare_var(Type::I64);
        self.b.def_var(lnode_v, lfirst);
        self.b.def_var(lidx_v, zero64);
        self.b.def_var(rnode_v, rfirst);
        self.b.def_var(ridx_v, zero64);
        self.b.def_var(rem_v, common);

        let head = self.b.create_block();
        let body = self.b.create_block();
        self.b.jump(head, &[]);

        self.b.switch_to_block(head);
        let rem = self.b.use_var(rem_v);
        let more = self.b.icmp(IntCC::Ugt, rem, zero64);
        self.b.brif(more, body, &[], prefix, &[]);

        self.b.switch_to_block(body);
        let (lkp, lvp) = self.btree_advance_front(lnode_v, lidx_v, &bt);
        let (rkp, rvp) = self.btree_advance_front(rnode_v, ridx_v, &bt);
        let fields = [(lkp, rkp, bt.k_ty), (lvp, rvp, bt.v_ty)];
        for (left, right, ty) in fields.into_iter().take(if is_set { 1 } else { 2 }) {
            let lhs = Place::Mem(left, None);
            let rhs = Place::Mem(right, None);
            let equal = match comparison {
                BTreeComparison::Equal { .. } => self.emit_value_eq(lhs, rhs, ty, expr)?,
                BTreeComparison::Order(ord_ty) => {
                    let order = self.emit_value_cmp(lhs, rhs, ty, ord_ty, expr)?;
                    let raw = self.scalar(order, ord_ty)?;
                    self.b.def_var(result, raw);
                    self.b.icmp(IntCC::Eq, raw, zero8)
                }
            };
            let next = self.b.create_block();
            self.b.brif(equal, next, &[], done_bb, &[]);
            self.b.switch_to_block(next);
        }
        let nrem = self.b.binary(BinaryOp::Isub, rem, one64);
        self.b.def_var(rem_v, nrem);
        self.b.jump(head, &[]);

        self.b.switch_to_block(prefix);
        self.b.def_var(result, prefix_result);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        let value = self.b.use_var(result);
        let out = match comparison {
            BTreeComparison::Equal { negate: true } => self.b.binary(BinaryOp::Bxor, value, one8),
            _ => value,
        };
        Ok(Some(V::Scalar(out)))
    }

    pub(super) fn fmt_debug_thunk(&mut self, inner_ty: Ty, node: u32) -> R<Option<Value>> {
        Ok(self.fmt_debug_thunk_fn(inner_ty, node)?.map(|id| self.b.func_addr(id)))
    }

    pub(super) fn fmt_debug_thunk_fn(&mut self, inner_ty: Ty, node: u32) -> R<Option<FuncId>> {
        if let Some(thunk) = self.fmt_box_dyn_error_thunk(inner_ty, true)? {
            return Ok(Some(thunk));
        }
        let sk = self.world.tys.kind(inner_ty);
        let supported = if self.is_nul_error(inner_ty)
            || self.btree_map_layout(inner_ty)?.is_some()
            || self.btree_set_layout(inner_ty)?.is_some()
            || self.btree_iter_layout(inner_ty)?.is_some()
            || self.weak_rc_arc_layout(inner_ty)?.is_some()
            || self.rc_arc_layout(inner_ty)?.is_some_and(|ra| !ra.is_dyn)
            || self.is_hash_map_or_set(inner_ty)?
            || (sk.is_ref() && self.world.tys.inner(inner_ty) == Tys::STR)
        {
            true
        } else if let Some(target) = self.dyn_fmt_target(inner_ty)? {
            let Some(debug) = self.world.path_def("core::fmt::Debug::fmt").or_else(|| {
                self.world
                    .path_def("core::fmt::Debug")
                    .and_then(|t| self.world.trait_method(t, "fmt"))
            }) else {
                return Ok(None);
            };
            self.dyn_vtable_has_method(self.world.tys.a(target), debug)
                || self
                    .world
                    .resolve_trait_call(debug, &[target])
                    .is_some_and(|(method, _)| method != debug)
        } else if sk.is_ref() && self.world.tys.kind(self.world.tys.inner(inner_ty)) == K::Slice {
            let sl = self.world.tys.inner(inner_ty);
            !matches!(self.world.tys.kind(self.world.tys.inner(sl)), K::Slice | K::Str | K::Dyn)
        } else if (sk.is_ref()
            && self.world.tys.kind(self.world.tys.inner(inner_ty)) == K::Adt
            && matches!(
                self.world.path_small(self.world.tys.a(self.world.tys.inner(inner_ty))).as_str(),
                "std::ffi::os_str::OsStr" | "std::path::Path" | "core::ffi::c_str::CStr" | "std::ffi::c_str::CStr"
            ))
            || sk.is_int()
            || matches!(sk, K::Bool | K::Char | K::F32 | K::F64 | K::Ptr | K::PtrMut | K::FnPtr)
        {
            true
        } else if sk == K::Array {
            !matches!(self.world.tys.kind(self.world.tys.inner(inner_ty)), K::Slice | K::Str | K::Dyn)
        } else if sk == K::Tuple {
            !self
                .world
                .tys
                .args_of(inner_ty)
                .iter()
                .any(|&t| matches!(self.world.tys.kind(t), K::Slice | K::Str | K::Dyn))
        } else if sk == K::Adt {
            let adt = self.world.tys.a(inner_ty);
            let p = self.world.path_small(adt);
            if (self.world.prelude_def("Option", true) == Some(adt) || self.is_std_range(inner_ty) || self.is_range_inclusive_ty(inner_ty))
                && self.world.tys.args_of(inner_ty).len() == 1
            {
                !matches!(self.world.tys.kind(self.world.tys.arg(inner_ty, 0)), K::Slice | K::Str | K::Dyn)
            } else if p == "std::sync::poison::rwlock::RwLock" && self.rwlock_offsets(inner_ty)?.is_some() {
                true
            } else if self.world.prelude_def("Result", true) == Some(adt) && self.world.tys.args_of(inner_ty).len() == 2 {
                !matches!(self.world.tys.kind(self.world.tys.arg(inner_ty, 0)), K::Slice | K::Str | K::Dyn)
                    && !matches!(self.world.tys.kind(self.world.tys.arg(inner_ty, 1)), K::Slice | K::Str | K::Dyn)
            } else if (self.world.path_eq(adt, "core::cell::Cell") || p == "std::sync::once_lock::OnceLock")
                && self.world.tys.args_of(inner_ty).len() == 1
                || (self.world.lang_def("owned_box") == Some(adt)
                    && self
                        .world
                        .tys
                        .args_of(inner_ty)
                        .first()
                        .is_some_and(|&t| self.world.tys.kind(t) != K::Dyn))
                || matches!(
                    p.as_str(),
                    "alloc::io::buffered::bufwriter::BufWriter"
                        | "alloc::borrow::Cow"
                        | "std::thread::join_handle::JoinHandle"
                        | "std::thread::id::ThreadId"
                        | "std::sync::mpsc::Sender"
                        | "std::sync::mpsc::SyncSender"
                        | "std::process::ExitStatus"
                        | "std::path::StripPrefixError"
                        | "core::fmt::Alignment"
                        | "core::num::error::IntErrorKind"
                        | "core::fmt::Error"
                        | "core::io::error::ErrorKind"
                        | "std::io::error::ErrorKind"
                        | "core::net::ip_addr::IpAddr"
                        | "core::net::ip_addr::Ipv4Addr"
                        | "core::net::ip_addr::Ipv6Addr"
                        | "core::net::socket_addr::SocketAddr"
                        | "core::net::socket_addr::SocketAddrV4"
                        | "core::net::socket_addr::SocketAddrV6"
                        | "std::path::PathBuf"
                        | "std::ffi::os_str::OsString"
                        | "core::num::error::ParseIntError"
                        | "core::num::error::TryFromIntError"
                        | "alloc::collections::TryReserveError"
                        | "core::str::error::Utf8Error"
                        | "std::env::VarError"
                )
                || matches!(
                    p.as_str(),
                    "core::marker::PhantomData"
                        | "core::marker::PhantomPinned"
                        | "core::cell::UnsafeCell"
                        | "core::task::poll::Poll"
                        | "core::pin::Pin"
                )
                || (p == "core::ptr::non_null::NonNull" && matches!(self.lay(inner_ty)?.repr, Repr::Scalar(_)))
                || self.x86_integer_vector(inner_ty).is_some()
                || self.is_atomic_pointer(inner_ty)
                || self.world.prelude_def("String", true) == Some(adt)
            {
                true
            } else if self.world.prelude_def("String", true) != Some(adt)
                && let Some((_, _, _, elem_ty)) = self.vec_field_offsets(inner_ty)?
            {
                !matches!(self.world.tys.kind(elem_ty), K::Slice | K::Str | K::Dyn)
            } else if let Some(vi) = self.vec_into_iter_offsets(inner_ty)? {
                !matches!(self.world.tys.kind(vi.elem_ty), K::Slice | K::Str | K::Dyn)
            } else {
                false
            }
        } else {
            false
        };
        if !supported {
            return Ok(None);
        }
        self.fmt_thunk_fn(inner_ty, None, node)
    }

    pub(super) fn fmt_dyn_display_thunk_fn(&mut self, inner_ty: Ty, node: u32) -> R<Option<FuncId>> {
        if let Some(thunk) = self.fmt_box_dyn_error_thunk(inner_ty, false)? {
            return Ok(Some(thunk));
        }
        let Some(display) = self.world.path_def("core::fmt::Display::fmt").or_else(|| {
            self.world
                .path_def("core::fmt::Display")
                .and_then(|t| self.world.trait_method(t, "fmt"))
        }) else {
            return Ok(None);
        };
        if self.world.tys.kind(inner_ty) == K::Adt
            && self.world.path_eq(self.world.tys.a(inner_ty), "core::num::nonzero::NonZero")
            && let Some(&elem_ty) = self.world.tys.args_of(inner_ty).first()
            && self.world.tys.kind(elem_ty).is_int()
        {
            let args = self.world.tys.tuple(&[elem_ty]);
            let abi = self.abi_for(display, args, node)?;
            return Ok(Some(abi.func));
        }
        if self.is_case_iter(inner_ty)
            || self.is_str_escape_display(inner_ty)
            || self.char_escape_debug_layout_ok(inner_ty)?
            || self.global_box_inner(inner_ty)?.is_some()
            || self.world.tys.kind(inner_ty) == K::Adt && self.world.path_eq(self.world.tys.a(inner_ty), "std::sync::poison::PoisonError")
        {
            return self.fmt_thunk_fn(inner_ty, Some(display), node);
        }
        if let Some(ra) = self.rc_arc_layout(inner_ty)?
            && !ra.is_dyn
            && !matches!(self.world.tys.kind(ra.elem_ty), K::Dyn)
        {
            return self.fmt_thunk_fn(inner_ty, Some(display), node);
        }
        if self.world.tys.kind(inner_ty) == K::Adt
            && self.world.path_small(self.world.tys.a(inner_ty)) == "alloc::borrow::Cow"
            && self
                .world
                .tys
                .args_of(inner_ty)
                .last()
                .is_some_and(|&t| matches!(self.world.tys.kind(t), K::Adt | K::Str))
        {
            return self.fmt_thunk_fn(inner_ty, Some(display), node);
        }
        let Some(target) = self.dyn_fmt_target(inner_ty)? else {
            return Ok(None);
        };
        if !self.dyn_vtable_has_method(self.world.tys.a(target), display)
            && !self
                .world
                .resolve_trait_call(display, &[target])
                .is_some_and(|(method, _)| method != display)
        {
            return Ok(None);
        }
        self.fmt_thunk_fn(inner_ty, Some(display), node)
    }

    fn fmt_thunk_fn(&mut self, inner_ty: Ty, display: Option<u32>, node: u32) -> R<Option<FuncId>> {
        let Some(fmt_def) = self.world.path_def("core::fmt::Formatter") else {
            return Ok(None);
        };
        let fmt_g: Vec<Ty> = self
            .world
            .param_kinds(fmt_def)
            .map(|ks| {
                ks.iter()
                    .filter(|&&k| k == nanorust_export::schema::PARAM_LIFETIME)
                    .map(|_| Tys::REGION)
                    .collect()
            })
            .unwrap_or_default();
        let fmt_inner = self.world.tys.adt(fmt_def, &fmt_g);
        let fmt_ty = self.world.tys.reference(fmt_inner, true);
        let Some(err_def) = self.world.path_def("core::fmt::Error") else {
            return Ok(None);
        };
        let err_ty = self.world.tys.adt(err_def, &[]);
        let Some(res_def) = self.world.prelude_def("Result", true) else {
            return Ok(None);
        };
        let ret_ty = self.world.tys.adt(res_def, &[Tys::UNIT, err_ty]);
        let ret_ir = match self.lay(ret_ty)?.repr {
            Repr::Scalar(t) => vec![ir_scalar(t)],
            _ => return Ok(None),
        };
        let tsig = Signature::new(&[Type::Ptr, Type::Ptr], &ret_ir);
        let kind = if display.is_some() { "display" } else { "debug" };
        let name = format!("__front_fmt_{kind}_{:016x}", self.stable_ty_hash(inner_ty));
        let thunk_id = self
            .ctx
            .get_or_declare_func(self.module, &name, tsig.clone(), Linkage::Local, Visibility::Default);
        if self.module.func(thunk_id).body.is_none() {
            let mut new_scopes = ScopeArena {
                items: Vec::new(),
                marks: Vec::new(),
                epoch: 0,
            };
            new_scopes.push_empty();
            let saved_b = std::mem::replace(&mut self.b, FunctionBuilder::new(&tsig));
            let saved_scopes = std::mem::replace(&mut self.scopes, new_scopes);
            let saved_temps = std::mem::take(&mut self.temps);
            let saved_chain = std::mem::take(&mut self.chain_cache);
            let saved_pad = std::mem::take(&mut self.pad_cache);
            let saved_resume = self.resume_chain.take();
            let saved_cached = std::mem::take(&mut self.cached_scope_pad);

            let entry = self.b.entry_block();
            let ps = self.b.block_params(entry).to_vec();
            let recv_ty = self.world.tys.reference(inner_ty, false);
            let recv = (V::Scalar(ps[0]), recv_ty);
            let fmt = (V::Scalar(ps[1]), fmt_ty);
            let res = if let Some(method) = display {
                if self.is_case_iter(inner_ty) {
                    self.case_display(recv, fmt, ret_ty, node)
                } else if self.is_str_escape_display(inner_ty) {
                    self.emit_escape_str_display_fmt(recv, fmt, ret_ty, node)
                } else if self.world.tys.kind(inner_ty) == K::Adt
                    && self.world.path_eq(self.world.tys.a(inner_ty), "std::sync::poison::PoisonError")
                {
                    if let Some(abi) = self.fmt_write_str_abi(self.world.tys.inner(fmt_ty), node)? {
                        self.emit_fmt_write_str(&abi, fmt.0, fmt.1, "poisoned lock: another task failed inside", ret_ty)
                            .map(Some)
                    } else {
                        Ok(None)
                    }
                } else if self.char_escape_debug_layout_ok(inner_ty)? {
                    self.try_lower_char_escape_debug_display(recv, fmt, ret_ty, node)
                } else if self.global_box_inner(inner_ty)?.is_some() {
                    self.try_lower_box_display_fmt(inner_ty, recv, fmt, ret_ty, node)
                } else if self.world.tys.kind(inner_ty) == K::Adt
                    && self.world.path_small(self.world.tys.a(inner_ty)) == "alloc::borrow::Cow"
                {
                    self.lower_cow_display_fmt(recv, fmt, ret_ty, node)
                } else if let Some(ra) = self.rc_arc_layout(inner_ty)?
                    && !ra.is_dyn
                {
                    let addr = self.scalar(recv.0, recv.1)?;
                    if let Some(derefed) = self.try_inline_sync_guard_deref(addr, inner_ty, ra.elem_ty)? {
                        let elem_ref = self.world.tys.reference(ra.elem_ty, false);
                        let fargs = [(derefed, elem_ref), fmt];
                        if let Some((impl_fn, rlist)) = self.world.resolve_trait_call(method, &[ra.elem_ty])
                            && let rargs = self.world.tys.tuple(&rlist)
                            && (!self.world.ext.def_src.contains_key(&impl_fn)
                                || (self.ctx.allow_cold_mono && self.world.def_node[impl_fn as usize] != NONE)
                                || self.world.ext_mono(impl_fn, rargs).is_some())
                        {
                            let abi = self.abi_for(impl_fn, rargs, node)?;
                            self.call_args(&abi, &fargs, ret_ty).map(Some)
                        } else {
                            self.try_lower_std_call(method, &fargs, ret_ty, node)
                        }
                    } else {
                        Ok(None)
                    }
                } else {
                    self.lower_dyn_fmt(method, recv, fmt, ret_ty, node)
                }
            } else if self.world.tys.kind(inner_ty).is_int() {
                self.debug_integer(recv, fmt, ret_ty, node).map(Some)
            } else {
                self.try_lower_debug_fmt_extra(recv, fmt, ret_ty, node)
            };
            let built = match res {
                Ok(Some(v)) => match self.scalar(v, ret_ty) {
                    Ok(rv) => {
                        self.b.ret(&[rv]);
                        Ok(Some(()))
                    }
                    Err(e) => Err(e),
                },
                Ok(None) => Ok(None),
                Err(e) => Err(e),
            };

            let finished_b = std::mem::replace(&mut self.b, saved_b);
            self.scopes = saved_scopes;
            self.temps = saved_temps;
            self.chain_cache = saved_chain;
            self.pad_cache = saved_pad;
            self.resume_chain = saved_resume;
            self.cached_scope_pad = saved_cached;

            match built? {
                Some(()) => {
                    self.module.funcs[thunk_id].body = Some(finished_b.finish());
                }
                None => return Ok(None),
            }
        }
        Ok(Some(thunk_id))
    }

    fn fmt_box_dyn_error_thunk(&mut self, inner_ty: Ty, is_debug: bool) -> R<Option<FuncId>> {
        if self.world.exported
            || self.world.tys.kind(inner_ty) != K::Adt
            || self.world.lang_def("owned_box") != Some(self.world.tys.a(inner_ty))
        {
            return Ok(None);
        }
        let Some(&box_inner) = self.world.tys.args_of(inner_ty).first() else {
            return Ok(None);
        };
        if self.world.tys.kind(box_inner) != K::Dyn {
            return Ok(None);
        }
        let Some((principal, _)) = self.world.dyn_principal_trait(self.world.tys.a(box_inner)) else {
            return Ok(None);
        };
        if self.world.path_small(principal) != "core::error::Error" {
            return Ok(None);
        }
        let Some(err_def) = self.world.path_def("core::fmt::Error") else {
            return Ok(None);
        };
        let err_ty = self.world.tys.adt(err_def, &[]);
        let Some(res_def) = self.world.prelude_def("Result", true) else {
            return Ok(None);
        };
        let ret_ty = self.world.tys.adt(res_def, &[Tys::UNIT, err_ty]);
        let ret_ir = match self.lay(ret_ty)?.repr {
            Repr::Scalar(t) => ir_scalar(t),
            _ => return Ok(None),
        };
        let tsig = Signature::new(&[Type::Ptr, Type::Ptr], &[ret_ir]);
        let kind_tag = if is_debug { "dbg" } else { "disp" };
        let name = format!("__front_fmt_box_err_{kind_tag}_{:016x}", self.stable_ty_hash(inner_ty));
        let thunk_id = self
            .ctx
            .get_or_declare_func(self.module, &name, tsig.clone(), Linkage::Local, Visibility::Default);
        if self.module.func(thunk_id).body.is_none() {
            let saved_b = std::mem::replace(&mut self.b, FunctionBuilder::new(&tsig));
            let entry = self.b.entry_block();
            let ps = self.b.block_params(entry).to_vec();
            let data_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), ps[0], 0);
            let vtable_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), ps[0], 8);
            let slot_off = if is_debug { 24 } else { 32 };
            let fn_ptr = self.b.load(Type::Ptr, MemFlags::aligned(8), vtable_ptr, slot_off);
            let call_sig = self.module.add_sig(tsig.clone());
            let res = self.b.call_indirect(call_sig, fn_ptr, &[data_ptr, ps[1]], &[ret_ir])[0];
            self.b.ret(&[res]);
            let finished_b = std::mem::replace(&mut self.b, saved_b);
            self.module.funcs[thunk_id].body = Some(finished_b.finish());
        }
        Ok(Some(thunk_id))
    }

    pub(super) fn try_lower_btree_debug_fmt(
        &mut self,
        (recv_val, recv_ty): (V, Ty),
        (fmt_val, fmt_ty): (V, Ty),
        ret_ty: Ty,
        depth: u8,
        expr: u32,
    ) -> R<Option<V>> {
        let self_ty = self.world.tys.inner(recv_ty);
        let (bt, map_off, is_set) = if let Some(bt) = self.btree_map_layout(self_ty)? {
            (bt, 0u64, false)
        } else if let Some((mo, _, bt)) = self.btree_set_layout(self_ty)? {
            (bt, mo, true)
        } else if let Some(_il) = self.btree_iter_layout(self_ty)? {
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
            let write_str_abi = self.abi_for(write_str_def, write_str_args, expr)?;
            return self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, "[]", ret_ty).map(Some);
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
        let recv_ptr = self.scalar(recv_val, recv_ty)?;
        let map_ptr = self.ptr_add(recv_ptr, map_off);
        let dest = self.dest(ret_ty)?;
        let join = self.b.create_block();

        let r_open = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, "{", ret_ty)?;
        let open_p = self.spill(r_open, ret_ty)?;
        let err_open = self.b.create_block();
        let after_open = self.b.create_block();
        if let Some(cond) = self.variant_test(open_p, ret_ty, err_v)? {
            self.b.brif(cond, err_open, &[], after_open, &[]);
        } else {
            self.b.jump(after_open, &[]);
        }
        self.b.switch_to_block(err_open);
        if let Some(d) = dest {
            let ev = self.read(open_p, ret_ty)?;
            self.store(d, ev, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(after_open);
        let total = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.length_off as i32);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let has_elems = self.b.icmp(IntCC::Ugt, total, zero64);
        let loop_init = self.b.create_block();
        let close_bb = self.b.create_block();
        self.b.brif(has_elems, loop_init, &[], close_bb, &[]);

        self.b.switch_to_block(loop_init);
        let root = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, bt.root_node_off as i32);
        let height = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.root_height_off as i32);
        let first = self.btree_first_leaf(root, height, &bt);
        let node_var = self.b.declare_var(Type::Ptr);
        let idx_var = self.b.declare_var(Type::I64);
        let pos_var = self.b.declare_var(Type::I64);
        self.b.def_var(node_var, first);
        self.b.def_var(idx_var, zero64);
        self.b.def_var(pos_var, zero64);

        let head = self.b.create_block();
        let body = self.b.create_block();
        self.b.jump(head, &[]);

        self.b.switch_to_block(head);
        let pos = self.b.use_var(pos_var);
        let more = self.b.icmp(IntCC::Ult, pos, total);
        self.b.brif(more, body, &[], close_bb, &[]);

        self.b.switch_to_block(body);
        let need_sep = self.b.icmp(IntCC::Ne, pos, zero64);
        let sep_bb = self.b.create_block();
        let fmt_k_bb = self.b.create_block();
        self.b.brif(need_sep, sep_bb, &[], fmt_k_bb, &[]);

        self.b.switch_to_block(sep_bb);
        let r_sep = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, ", ", ret_ty)?;
        let sep_p = self.spill(r_sep, ret_ty)?;
        let err_sep = self.b.create_block();
        if let Some(cond) = self.variant_test(sep_p, ret_ty, err_v)? {
            self.b.brif(cond, err_sep, &[], fmt_k_bb, &[]);
        } else {
            self.b.jump(fmt_k_bb, &[]);
        }
        self.b.switch_to_block(err_sep);
        if let Some(d) = dest {
            let ev = self.read(sep_p, ret_ty)?;
            self.store(d, ev, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(fmt_k_bb);
        let (kp, vp) = self.btree_advance_front(node_var, idx_var, &bt);
        let k_ref_ty = self.world.tys.reference(bt.k_ty, false);
        let r_k = if let Some(inlined) = self.try_lower_debug_fmt((V::Scalar(kp), k_ref_ty), (fmt_val, fmt_ty), ret_ty, depth + 1, expr)? {
            inlined
        } else {
            let dargs = self.world.tys.tuple(&[bt.k_ty]);
            let dabi = self.abi_for(debug_fmt_def, dargs, expr)?;
            self.call_args(&dabi, &[(V::Scalar(kp), k_ref_ty), (fmt_val, fmt_ty)], ret_ty)?
        };
        let k_p = self.spill(r_k, ret_ty)?;
        let err_k = self.b.create_block();
        let after_k = self.b.create_block();
        if let Some(cond) = self.variant_test(k_p, ret_ty, err_v)? {
            self.b.brif(cond, err_k, &[], after_k, &[]);
        } else {
            self.b.jump(after_k, &[]);
        }
        self.b.switch_to_block(err_k);
        if let Some(d) = dest {
            let ev = self.read(k_p, ret_ty)?;
            self.store(d, ev, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(after_k);
        if !is_set {
            let r_col = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, ": ", ret_ty)?;
            let col_p = self.spill(r_col, ret_ty)?;
            let err_col = self.b.create_block();
            let fmt_v_bb = self.b.create_block();
            if let Some(cond) = self.variant_test(col_p, ret_ty, err_v)? {
                self.b.brif(cond, err_col, &[], fmt_v_bb, &[]);
            } else {
                self.b.jump(fmt_v_bb, &[]);
            }
            self.b.switch_to_block(err_col);
            if let Some(d) = dest {
                let ev = self.read(col_p, ret_ty)?;
                self.store(d, ev, ret_ty)?;
            }
            self.b.jump(join, &[]);

            self.b.switch_to_block(fmt_v_bb);
            let v_ref_ty = self.world.tys.reference(bt.v_ty, false);
            let r_v =
                if let Some(inlined) = self.try_lower_debug_fmt((V::Scalar(vp), v_ref_ty), (fmt_val, fmt_ty), ret_ty, depth + 1, expr)? {
                    inlined
                } else {
                    let dargs = self.world.tys.tuple(&[bt.v_ty]);
                    let dabi = self.abi_for(debug_fmt_def, dargs, expr)?;
                    self.call_args(&dabi, &[(V::Scalar(vp), v_ref_ty), (fmt_val, fmt_ty)], ret_ty)?
                };
            let v_p = self.spill(r_v, ret_ty)?;
            let err_v_bb = self.b.create_block();
            let next_bb = self.b.create_block();
            if let Some(cond) = self.variant_test(v_p, ret_ty, err_v)? {
                self.b.brif(cond, err_v_bb, &[], next_bb, &[]);
            } else {
                self.b.jump(next_bb, &[]);
            }
            self.b.switch_to_block(err_v_bb);
            if let Some(d) = dest {
                let ev = self.read(v_p, ret_ty)?;
                self.store(d, ev, ret_ty)?;
            }
            self.b.jump(join, &[]);
            self.b.switch_to_block(next_bb);
        }
        let npos = self.b.binary(BinaryOp::Iadd, pos, one64);
        self.b.def_var(pos_var, npos);
        self.b.jump(head, &[]);

        self.b.switch_to_block(close_bb);
        let r_close = self.emit_fmt_write_str(&write_str_abi, fmt_val, fmt_ty, "}", ret_ty)?;
        if let Some(d) = dest {
            self.store(d, r_close, ret_ty)?;
        }
        self.b.jump(join, &[]);

        self.b.switch_to_block(join);
        match dest {
            Some(d) => self.read(d, ret_ty).map(Some),
            None => Ok(Some(V::Zst)),
        }
    }

    fn emit_btree_get(
        &mut self,
        map_ptr: Value,
        bt: &BTreeLayout,
        query: (V, Ty),
        field: (u64, u64),
        ret_ty: Ty,
        expr: u32,
    ) -> R<Option<V>> {
        if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(ret_ty)) {
            return Ok(None);
        }
        let opt_def = self.world.tys.a(ret_ty);
        let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
            return Ok(None);
        };
        let Some(none_v) = self.adt_variant_by_name(opt_def, "None") else {
            return Ok(None);
        };
        let Some((found, node, idx, _)) = self.emit_btree_find(map_ptr, bt, query.0, query.1, expr)? else {
            return Ok(None);
        };
        let dest = self.dest(ret_ty)?;
        let some_bb = self.b.create_block();
        let none_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(found, some_bb, &[], none_bb, &[]);
        self.b.switch_to_block(some_bb);
        let vp = self.btree_elem_ptr(node, field.0, field.1, idx);
        let sv = self.construct(ret_ty, some_v, &[V::Scalar(vp)])?;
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

    fn emit_btree_retain(&mut self, map_ptr: Value, map_ty: Ty, bt: &BTreeLayout, callback: (V, Ty), set: bool, expr: u32) -> R<Option<V>> {
        let Some(opt_def) = self.world.prelude_def("Option", true) else {
            return Ok(None);
        };
        let map_lay = self.lay(map_ty)?;
        let new_slot = self.slot(map_lay.size.max(1), map_lay.align.max(1))?;
        let zero8 = self.b.iconst(Type::I8, 0);
        let zero64 = self.b.iconst(Type::I64, 0);
        let one64 = self.b.iconst(Type::I64, 1);
        let null_p = self.b.iconst(Type::Ptr, 0);
        let msz = self.b.iconst(Type::I64, map_lay.size.max(1) as u128);
        self.b.memset(new_slot, zero8, msz);
        self.b.store(MemFlags::aligned(8), null_p, new_slot, bt.root_node_off as i32);
        self.btree_store_opt_tag(new_slot, bt.root_tag, false);
        self.b.store(MemFlags::aligned(8), zero64, new_slot, bt.root_height_off as i32);
        self.b.store(MemFlags::aligned(8), zero64, new_slot, bt.length_off as i32);

        let f_ty = callback.1;
        let f_place = self.spill(callback.0, f_ty)?;
        let old_len = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.length_off as i32);
        let has_elems = self.b.icmp(IntCC::Ne, old_len, zero64);
        let work_bb = self.b.create_block();
        let loop_hdr = self.b.create_block();
        let loop_body = self.b.create_block();
        let keep_bb = self.b.create_block();
        let drop_bb = self.b.create_block();
        let step_bb = self.b.create_block();
        let swap_bb = self.b.create_block();
        let done_bb = self.b.create_block();
        self.b.brif(has_elems, work_bb, &[], done_bb, &[]);

        self.b.switch_to_block(work_bb);
        let old_root = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, bt.root_node_off as i32);
        let old_height = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.root_height_off as i32);
        let first_leaf = self.btree_first_leaf(old_root, old_height, bt);
        let node_var = self.b.declare_var(Type::Ptr);
        let idx_var = self.b.declare_var(Type::I64);
        let rem_var = self.b.declare_var(Type::I64);
        self.b.def_var(node_var, first_leaf);
        self.b.def_var(idx_var, zero64);
        self.b.def_var(rem_var, old_len);
        self.b.jump(loop_hdr, &[]);

        self.b.switch_to_block(loop_hdr);
        let rem = self.b.use_var(rem_var);
        let more = self.b.icmp(IntCC::Ne, rem, zero64);
        self.b.brif(more, loop_body, &[], swap_bb, &[]);

        self.b.switch_to_block(loop_body);
        let (kp, vp) = self.btree_advance_front(node_var, idx_var, bt);
        let k_ref_ty = self.world.tys.reference(bt.k_ty, false);
        let v_ref_ty = self.world.tys.reference(bt.v_ty, true);
        let call_args = [(V::Scalar(kp), k_ref_ty), (V::Scalar(vp), v_ref_ty)];
        let call_args = &call_args[..if set { 1 } else { 2 }];
        let keep_v = if self.world.tys.kind(f_ty) == K::Closure {
            self.call_closure_place_with_pad(f_place, f_ty, call_args, None, expr)?
        } else {
            let fv = self.read(f_place, f_ty)?;
            self.call_callable_val(fv, f_ty, call_args, Tys::BOOL, expr)?
        };
        if !self.dead() {
            let keep = self.scalar(keep_v, Tys::BOOL)?;
            self.b.brif(keep, keep_bb, &[], drop_bb, &[]);
        }

        self.b.switch_to_block(keep_bb);
        let k_val = self.read(Place::Mem(kp, None), bt.k_ty)?;
        let v_val = self.read(Place::Mem(vp, None), bt.v_ty)?;
        let opt_v_ty = self.world.tys.adt(opt_def, &[bt.v_ty]);
        self.emit_btree_insert(new_slot, bt, k_val, v_val, opt_v_ty, expr)?
            .ok_or(Error::Unsupported("retained tree insertion", expr))?;
        if !self.dead() {
            self.b.jump(step_bb, &[]);
        }

        self.b.switch_to_block(drop_bb);
        if self.needs_drop(bt.k_ty)? {
            let pad = self.cleanup_pad()?;
            self.drop_glue(kp, bt.k_ty, pad)?;
        }
        if !self.dead() && self.needs_drop(bt.v_ty)? {
            let pad = self.cleanup_pad()?;
            self.drop_glue(vp, bt.v_ty, pad)?;
        }
        if !self.dead() {
            self.b.jump(step_bb, &[]);
        }

        self.b.switch_to_block(step_bb);
        let nrem = self.b.binary(BinaryOp::Isub, rem, one64);
        self.b.def_var(rem_var, nrem);
        self.b.jump(loop_hdr, &[]);

        self.b.switch_to_block(swap_bb);
        let pad = self.cleanup_pad()?;
        let mut dstate = super::stdlib::DropState::new(pad);
        let _ = self.emit_btree_clear_opts(map_ptr, bt, &mut dstate, false)?;
        self.b.memcpy(map_ptr, new_slot, msz);
        self.b.jump(done_bb, &[]);

        self.b.switch_to_block(done_bb);
        if self.needs_drop(f_ty)? {
            let fa = self.place_addr(f_place, f_ty, expr)?;
            let pad2 = self.cleanup_pad()?;
            self.drop_glue(fa, f_ty, pad2)?;
        }
        Ok(Some(V::Zst))
    }

    pub(super) fn try_lower_btree_method(&mut self, def: u32, values: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<Option<V>> {
        if values.is_empty() {
            return Ok(None);
        }
        let name = self.world.name(def).to_string();
        let recv_ty = values[0].1;
        if !self.world.tys.kind(recv_ty).is_ref() {
            if let Some((bt, occupied)) = self.btree_occupied_entry_layout(recv_ty)?
                && values.len() == 1
                && matches!(name.as_str(), "into_mut" | "remove")
            {
                let op = self.spill(values[0].0, recv_ty)?;
                let oaddr = self.place_addr(op, recv_ty, expr)?;
                let node = self.b.load(Type::Ptr, MemFlags::aligned(8), oaddr, occupied.node as i32);
                let idx = self.b.load(Type::I64, MemFlags::aligned(8), oaddr, occupied.idx as i32);
                if name == "into_mut" && self.world.tys.kind(ret_ty) == K::RefMut && self.world.tys.inner(ret_ty) == bt.v_ty {
                    return Ok(Some(V::Scalar(self.btree_elem_ptr(node, bt.vals_off, bt.v_size, idx))));
                }
                if name == "remove"
                    && ret_ty == bt.v_ty
                    && let Some(dealloc) = self.alloc_import("__rust_dealloc")
                {
                    let map = self.b.load(Type::Ptr, MemFlags::aligned(8), oaddr, occupied.map as i32);
                    let height = self.b.load(Type::I64, MemFlags::aligned(8), oaddr, occupied.height as i32);
                    let key = self.slot(bt.k_size.max(1), bt.k_align)?;
                    let value = self.slot(bt.v_size.max(1), bt.v_align)?;
                    self.emit_btree_remove_at(map, &bt, node, idx, height, Some(key), value, dealloc)?;
                    if self.needs_drop(bt.k_ty)? {
                        self.temps.push(Owned::Temp { addr: value, ty: bt.v_ty });
                        let pad = self.cleanup_pad()?;
                        self.release_held(&[value]);
                        self.drop_glue(key, bt.k_ty, pad)?;
                    }
                    return self.canonical_owned(value, bt.v_ty).map(Some);
                }
            }
            if let Some((bt, vac_key_off, vac_map_off)) = self.btree_vacant_entry_layout(recv_ty)? {
                if name == "insert"
                    && values.len() == 2
                    && self.world.tys.kind(ret_ty) == K::RefMut
                    && self.world.tys.inner(ret_ty) == bt.v_ty
                {
                    let vp = self.spill(values[0].0, recv_ty)?;
                    let vaddr = self.place_addr(vp, recv_ty, expr)?;
                    let kaddr = self.ptr_add(vaddr, vac_key_off);
                    let kv = self.read(Place::Mem(kaddr, None), bt.k_ty)?;
                    let mp = self.b.load(Type::Ptr, MemFlags::aligned(8), vaddr, vac_map_off as i32);
                    let Some(ins_vp) = self.emit_btree_insert_val_ptr(mp, &bt, kv, values[1].0, expr)? else {
                        return Ok(None);
                    };
                    return Ok(Some(V::Scalar(ins_vp)));
                }
                if name == "into_key" && values.len() == 1 && ret_ty == bt.k_ty {
                    let vp = self.spill(values[0].0, recv_ty)?;
                    let vaddr = self.place_addr(vp, recv_ty, expr)?;
                    let kaddr = self.ptr_add(vaddr, vac_key_off);
                    return self.read(Place::Mem(kaddr, None), bt.k_ty).map(Some);
                }
            }
            if let Some(el) = self.btree_entry_layout(recv_ty)? {
                let bt = &el.bt;
                let entry_place = self.spill(values[0].0, recv_ty)?;
                match name.as_str() {
                    "or_insert"
                        if values.len() == 2 && self.world.tys.kind(ret_ty) == K::RefMut && self.world.tys.inner(ret_ty) == bt.v_ty =>
                    {
                        if self.alloc_import("__rust_alloc").is_none() || !self.btree_can_cmp_key(bt.k_ty, bt.k_ty)? {
                            return Ok(None);
                        }
                        let def_place = self.spill(values[1].0, bt.v_ty)?;
                        let Some(is_occ) = self.variant_test(entry_place, recv_ty, el.occ_v)? else {
                            return Ok(None);
                        };
                        let res_var = self.b.declare_var(Type::Ptr);
                        let occ_bb = self.b.create_block();
                        let vac_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        self.b.brif(is_occ, occ_bb, &[], vac_bb, &[]);

                        self.b.switch_to_block(occ_bb);
                        if self.needs_drop(bt.v_ty)? {
                            let da = self.place_addr(def_place, bt.v_ty, expr)?;
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(da, bt.v_ty, pad)?;
                        }
                        if !self.dead() {
                            let op = self.project_field_any(entry_place, recv_ty, el.occ_v, 0, expr)?;
                            let oaddr = self.place_addr(op, el.occupied.ty, expr)?;
                            let onode = self.b.load(Type::Ptr, MemFlags::aligned(8), oaddr, el.occupied.node as i32);
                            let oidx = self.b.load(Type::I64, MemFlags::aligned(8), oaddr, el.occupied.idx as i32);
                            let ovp = self.btree_elem_ptr(onode, bt.vals_off, bt.v_size, oidx);
                            self.b.def_var(res_var, ovp);
                            self.b.jump(done_bb, &[]);
                        }

                        self.b.switch_to_block(vac_bb);
                        let vp_p = self.project_field_any(entry_place, recv_ty, el.vac_v, 0, expr)?;
                        let vaddr = self.place_addr(vp_p, el.vac_ty, expr)?;
                        let kaddr = self.ptr_add(vaddr, el.vac_key_off);
                        let kv = self.read(Place::Mem(kaddr, None), bt.k_ty)?;
                        let mp = self.b.load(Type::Ptr, MemFlags::aligned(8), vaddr, el.vac_map_off as i32);
                        let vv = self.read(def_place, bt.v_ty)?;
                        let Some(ins_vp) = self.emit_btree_insert_val_ptr(mp, bt, kv, vv, expr)? else {
                            return Ok(None);
                        };
                        self.b.def_var(res_var, ins_vp);
                        self.b.jump(done_bb, &[]);

                        self.b.switch_to_block(done_bb);
                        return Ok(Some(V::Scalar(self.b.use_var(res_var))));
                    }
                    "or_default"
                        if values.len() == 1 && self.world.tys.kind(ret_ty) == K::RefMut && self.world.tys.inner(ret_ty) == bt.v_ty =>
                    {
                        if self.alloc_import("__rust_alloc").is_none() || !self.btree_can_cmp_key(bt.k_ty, bt.k_ty)? {
                            return Ok(None);
                        }
                        if let Some(default_trait) = self.world.path_def("core::default::Default")
                            && let Some(default_def) = self.world.trait_method(default_trait, "default")
                        {
                            let Some(is_occ) = self.variant_test(entry_place, recv_ty, el.occ_v)? else {
                                return Ok(None);
                            };
                            let res_var = self.b.declare_var(Type::Ptr);
                            let occ_bb = self.b.create_block();
                            let vac_bb = self.b.create_block();
                            let done_bb = self.b.create_block();
                            self.b.brif(is_occ, occ_bb, &[], vac_bb, &[]);

                            self.b.switch_to_block(occ_bb);
                            let op = self.project_field_any(entry_place, recv_ty, el.occ_v, 0, expr)?;
                            let oaddr = self.place_addr(op, el.occupied.ty, expr)?;
                            let onode = self.b.load(Type::Ptr, MemFlags::aligned(8), oaddr, el.occupied.node as i32);
                            let oidx = self.b.load(Type::I64, MemFlags::aligned(8), oaddr, el.occupied.idx as i32);
                            let ovp = self.btree_elem_ptr(onode, bt.vals_off, bt.v_size, oidx);
                            self.b.def_var(res_var, ovp);
                            self.b.jump(done_bb, &[]);

                            self.b.switch_to_block(vac_bb);
                            let vp_p = self.project_field_any(entry_place, recv_ty, el.vac_v, 0, expr)?;
                            let vaddr = self.place_addr(vp_p, el.vac_ty, expr)?;
                            let kaddr = self.ptr_add(vaddr, el.vac_key_off);
                            let kv = self.read(Place::Mem(kaddr, None), bt.k_ty)?;
                            let mp = self.b.load(Type::Ptr, MemFlags::aligned(8), vaddr, el.vac_map_off as i32);
                            let vv = self.lower_default_value(bt.v_ty, default_def, expr)?;
                            if !self.dead() {
                                let Some(ins_vp) = self.emit_btree_insert_val_ptr(mp, bt, kv, vv, expr)? else {
                                    return Ok(None);
                                };
                                self.b.def_var(res_var, ins_vp);
                                self.b.jump(done_bb, &[]);
                            }

                            self.b.switch_to_block(done_bb);
                            return Ok(Some(V::Scalar(self.b.use_var(res_var))));
                        }
                    }
                    "or_insert_with" | "or_insert_with_key"
                        if values.len() == 2 && self.world.tys.kind(ret_ty) == K::RefMut && self.world.tys.inner(ret_ty) == bt.v_ty =>
                    {
                        if self.alloc_import("__rust_alloc").is_none() || !self.btree_can_cmp_key(bt.k_ty, bt.k_ty)? {
                            return Ok(None);
                        }
                        let cb_ty = values[1].1;
                        let cb_place = self.spill(values[1].0, cb_ty)?;
                        let Some(is_occ) = self.variant_test(entry_place, recv_ty, el.occ_v)? else {
                            return Ok(None);
                        };
                        let res_var = self.b.declare_var(Type::Ptr);
                        let occ_bb = self.b.create_block();
                        let vac_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        self.b.brif(is_occ, occ_bb, &[], vac_bb, &[]);

                        self.b.switch_to_block(occ_bb);
                        if self.needs_drop(cb_ty)? {
                            let ca = self.place_addr(cb_place, cb_ty, expr)?;
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(ca, cb_ty, pad)?;
                        }
                        if !self.dead() {
                            let op = self.project_field_any(entry_place, recv_ty, el.occ_v, 0, expr)?;
                            let oaddr = self.place_addr(op, el.occupied.ty, expr)?;
                            let onode = self.b.load(Type::Ptr, MemFlags::aligned(8), oaddr, el.occupied.node as i32);
                            let oidx = self.b.load(Type::I64, MemFlags::aligned(8), oaddr, el.occupied.idx as i32);
                            let ovp = self.btree_elem_ptr(onode, bt.vals_off, bt.v_size, oidx);
                            self.b.def_var(res_var, ovp);
                            self.b.jump(done_bb, &[]);
                        }

                        self.b.switch_to_block(vac_bb);
                        let vp_p = self.project_field_any(entry_place, recv_ty, el.vac_v, 0, expr)?;
                        let vaddr = self.place_addr(vp_p, el.vac_ty, expr)?;
                        let kaddr = self.ptr_add(vaddr, el.vac_key_off);
                        let mp = self.b.load(Type::Ptr, MemFlags::aligned(8), vaddr, el.vac_map_off as i32);
                        let cb_val = self.read(cb_place, cb_ty)?;
                        let vv = if name == "or_insert_with_key" {
                            let k_ref_ty = self.world.tys.reference(bt.k_ty, false);
                            self.call_callable_val(cb_val, cb_ty, &[(V::Scalar(kaddr), k_ref_ty)], bt.v_ty, expr)?
                        } else {
                            self.call_callable_val(cb_val, cb_ty, &[], bt.v_ty, expr)?
                        };
                        if !self.dead() {
                            let kv = self.read(Place::Mem(kaddr, None), bt.k_ty)?;
                            let Some(ins_vp) = self.emit_btree_insert_val_ptr(mp, bt, kv, vv, expr)? else {
                                return Ok(None);
                            };
                            self.b.def_var(res_var, ins_vp);
                            self.b.jump(done_bb, &[]);
                        }

                        self.b.switch_to_block(done_bb);
                        return Ok(Some(V::Scalar(self.b.use_var(res_var))));
                    }
                    "and_modify" if values.len() == 2 && ret_ty == recv_ty => {
                        let cb_ty = values[1].1;
                        let cb_place = self.spill(values[1].0, cb_ty)?;
                        let Some(is_occ) = self.variant_test(entry_place, recv_ty, el.occ_v)? else {
                            return Ok(None);
                        };
                        let occ_bb = self.b.create_block();
                        let vac_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        self.b.brif(is_occ, occ_bb, &[], vac_bb, &[]);

                        self.b.switch_to_block(occ_bb);
                        let op = self.project_field_any(entry_place, recv_ty, el.occ_v, 0, expr)?;
                        let oaddr = self.place_addr(op, el.occupied.ty, expr)?;
                        let onode = self.b.load(Type::Ptr, MemFlags::aligned(8), oaddr, el.occupied.node as i32);
                        let oidx = self.b.load(Type::I64, MemFlags::aligned(8), oaddr, el.occupied.idx as i32);
                        let ovp = self.btree_elem_ptr(onode, bt.vals_off, bt.v_size, oidx);
                        let cb_val = self.read(cb_place, cb_ty)?;
                        let v_mut_ty = self.world.tys.reference(bt.v_ty, true);
                        let _ = self.call_callable_val(cb_val, cb_ty, &[(V::Scalar(ovp), v_mut_ty)], Tys::UNIT, expr)?;
                        if !self.dead() {
                            self.b.jump(done_bb, &[]);
                        }

                        self.b.switch_to_block(vac_bb);
                        if self.needs_drop(cb_ty)? {
                            let ca = self.place_addr(cb_place, cb_ty, expr)?;
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(ca, cb_ty, pad)?;
                        }
                        if !self.dead() {
                            self.b.jump(done_bb, &[]);
                        }

                        self.b.switch_to_block(done_bb);
                        return self.read(entry_place, ret_ty).map(Some);
                    }
                    _ => {}
                }
            }
            if matches!(name.as_str(), "into_iter" | "into_values" | "into_keys") && values.len() == 1 {
                if let Some(bt) = self.btree_map_layout(recv_ty)? {
                    let place = self.spill(values[0].0, recv_ty)?;
                    let map_ptr = self.place_addr(place, recv_ty, expr)?;
                    return self.emit_btree_iter_init(map_ptr, &bt, ret_ty, expr);
                }
                if let Some((map_off, _, bt)) = self.btree_set_layout(recv_ty)? {
                    let place = self.spill(values[0].0, recv_ty)?;
                    let base = self.place_addr(place, recv_ty, expr)?;
                    let map_ptr = self.ptr_add(base, map_off);
                    return self.emit_btree_iter_init(map_ptr, &bt, ret_ty, expr);
                }
            }
            return Ok(None);
        }
        let inner_ty = self.world.tys.inner(recv_ty);

        if let Some((bt, occupied)) = self.btree_occupied_entry_layout(inner_ty)? {
            let oaddr = self.scalar(values[0].0, recv_ty)?;
            if values.len() == 1
                && matches!(name.as_str(), "get" | "get_mut")
                && self.world.tys.kind(ret_ty).is_ref()
                && self.world.tys.inner(ret_ty) == bt.v_ty
            {
                let onode = self.b.load(Type::Ptr, MemFlags::aligned(8), oaddr, occupied.node as i32);
                let oidx = self.b.load(Type::I64, MemFlags::aligned(8), oaddr, occupied.idx as i32);
                let ovp = self.btree_elem_ptr(onode, bt.vals_off, bt.v_size, oidx);
                return Ok(Some(V::Scalar(ovp)));
            }
            if values.len() == 1 && name == "key" && self.world.tys.kind(ret_ty).is_ref() && self.world.tys.inner(ret_ty) == bt.k_ty {
                let onode = self.b.load(Type::Ptr, MemFlags::aligned(8), oaddr, occupied.node as i32);
                let oidx = self.b.load(Type::I64, MemFlags::aligned(8), oaddr, occupied.idx as i32);
                let okp = self.btree_elem_ptr(onode, bt.keys_off, bt.k_size, oidx);
                return Ok(Some(V::Scalar(okp)));
            }
        }
        if let Some((bt, vac_key_off, _)) = self.btree_vacant_entry_layout(inner_ty)?
            && values.len() == 1
            && name == "key"
            && self.world.tys.kind(ret_ty).is_ref()
            && self.world.tys.inner(ret_ty) == bt.k_ty
        {
            let vaddr = self.scalar(values[0].0, recv_ty)?;
            return Ok(Some(V::Scalar(self.ptr_add(vaddr, vac_key_off))));
        }

        if let Some(rl) = self.btree_range_layout(inner_ty)? {
            let range_ptr = self.scalar(values[0].0, recv_ty)?;
            if values.len() == 1 && name == "next" {
                return self.emit_btree_range_step(range_ptr, &rl, false, ret_ty, expr);
            }
            if values.len() == 1 && name == "next_back" {
                return self.emit_btree_range_step(range_ptr, &rl, true, ret_ty, expr);
            }
        }
        if name == "next"
            && values.len() == 1
            && let Some(layout) = self.btree_union_layout(inner_ty)?
        {
            let ptr = self.scalar(values[0].0, recv_ty)?;
            return self.emit_btree_union_next(ptr, &layout, ret_ty, expr);
        }
        if name == "next"
            && values.len() == 1
            && let Some(layout) = self.btree_search_layout(inner_ty)?
        {
            let ptr = self.scalar(values[0].0, recv_ty)?;
            return self.emit_btree_search_next(ptr, &layout, ret_ty, expr);
        }
        if let Some(il) = self.btree_iter_layout(inner_ty)? {
            let iter_ptr = self.scalar(values[0].0, recv_ty)?;
            if values.len() == 1 && name == "next" {
                return self.emit_btree_iter_step(iter_ptr, &il, false, ret_ty, expr);
            }
            if values.len() == 1 && name == "next_back" {
                return self.emit_btree_iter_step(iter_ptr, &il, true, ret_ty, expr);
            }
        }

        if let Some(bt) = self.btree_map_layout(inner_ty)? {
            let map_ptr = self.scalar(values[0].0, recv_ty)?;
            match name.as_str() {
                "index" if values.len() == 2 && self.world.tys.kind(ret_ty) == K::Ref && self.world.tys.inner(ret_ty) == bt.v_ty => {
                    let base = Place::Mem(map_ptr, None);
                    if let Some(place) = self.try_lower_btree_index(base, inner_ty, values[1].0, values[1].1, bt.v_ty, expr)? {
                        return self.place_addr(place, bt.v_ty, expr).map(|addr| Some(V::Scalar(addr)));
                    }
                }
                "append"
                    if values.len() == 2 && ret_ty == Tys::UNIT && self.world.tys.kind(recv_ty) == K::RefMut && values[1].1 == recv_ty =>
                {
                    let other = self.scalar(values[1].0, recv_ty)?;
                    return self.emit_btree_append(map_ptr, other, &bt, expr);
                }
                "fmt" if values.len() == 2 && !self.world.is_display_fmt_method(def) => {
                    return self.try_lower_debug_fmt(values[0], values[1], ret_ty, 0, expr);
                }
                "len" if values.len() == 1 && ret_ty == Tys::USIZE => {
                    let len = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.length_off as i32);
                    return Ok(Some(V::Scalar(len)));
                }
                "retain" if values.len() == 2 && ret_ty == Tys::UNIT => {
                    return self.emit_btree_retain(map_ptr, inner_ty, &bt, values[1], false, expr);
                }
                "is_empty" if values.len() == 1 && ret_ty == Tys::BOOL => {
                    let len = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.length_off as i32);
                    let zero = self.b.iconst(Type::I64, 0);
                    return Ok(Some(V::Scalar(self.b.icmp(IntCC::Eq, len, zero))));
                }
                "contains_key" if values.len() == 2 && ret_ty == Tys::BOOL => {
                    let Some((found, _, _, _)) = self.emit_btree_find(map_ptr, &bt, values[1].0, values[1].1, expr)? else {
                        return Ok(None);
                    };
                    return Ok(Some(V::Scalar(found)));
                }
                "get" | "get_mut" if values.len() == 2 => {
                    return self.emit_btree_get(map_ptr, &bt, values[1], (bt.vals_off, bt.v_size), ret_ty, expr);
                }
                "insert" if values.len() == 3 && values[1].1 == bt.k_ty && values[2].1 == bt.v_ty => {
                    return self.emit_btree_insert(map_ptr, &bt, values[1].0, values[2].0, ret_ty, expr);
                }
                "remove" if values.len() == 2 => {
                    return self.emit_btree_remove(map_ptr, &bt, values[1].0, values[1].1, ret_ty, expr);
                }
                "clear" if values.len() == 1 && ret_ty == Tys::UNIT => {
                    let pad = self.cleanup_pad()?;
                    let mut state = super::stdlib::DropState::new(pad);
                    if self.emit_btree_clear(map_ptr, &bt, &mut state)? {
                        return Ok(Some(V::Zst));
                    }
                }
                "split_off" if values.len() == 2 && ret_ty == inner_ty => {
                    let Some(dealloc_fn) = self.alloc_import("__rust_dealloc") else {
                        return Ok(None);
                    };
                    if self.alloc_import("__rust_alloc").is_none() || !self.btree_can_cmp_key(bt.k_ty, values[1].1)? {
                        return Ok(None);
                    }
                    let map_lay = self.lay(ret_ty)?;
                    let new_slot = self.slot(map_lay.size.max(1), map_lay.align.max(1))?;
                    let null_p = self.b.iconst(Type::Ptr, 0);
                    let zero64 = self.b.iconst(Type::I64, 0);
                    let one64 = self.b.iconst(Type::I64, 1);
                    let zero8 = self.b.iconst(Type::I8, 0);
                    self.b.store(MemFlags::aligned(8), null_p, new_slot, bt.root_node_off as i32);
                    self.btree_store_opt_tag(new_slot, bt.root_tag, false);
                    self.b.store(MemFlags::aligned(8), zero64, new_slot, bt.root_height_off as i32);
                    self.b.store(MemFlags::aligned(8), zero64, new_slot, bt.length_off as i32);
                    let k_slot = self.slot(bt.k_size.max(1), bt.k_align)?;
                    let v_slot = self.slot(bt.v_size.max(1), bt.v_align)?;
                    let loop_hdr = self.b.create_block();
                    let loop_body = self.b.create_block();
                    let done_bb = self.b.create_block();
                    self.b.jump(loop_hdr, &[]);
                    self.b.switch_to_block(loop_hdr);
                    let len = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.length_off as i32);
                    let empty = self.b.icmp(IntCC::Eq, len, zero64);
                    self.b.brif(empty, done_bb, &[], loop_body, &[]);
                    self.b.switch_to_block(loop_body);
                    let root = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, bt.root_node_off as i32);
                    let height = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.root_height_off as i32);
                    let last_leaf = self.btree_last_leaf(root, height, &bt);
                    let last_len = self.btree_load_len(last_leaf, &bt);
                    let last_idx = self.b.binary(BinaryOp::Isub, last_len, one64);
                    let last_kp = self.btree_elem_ptr(last_leaf, bt.keys_off, bt.k_size, last_idx);
                    let Some(ord) = self.btree_cmp_key(last_kp, bt.k_ty, values[1].0, values[1].1, expr)? else {
                        return Ok(None);
                    };
                    let ge_query = self.b.icmp(IntCC::Sge, ord, zero8);
                    let remove_bb = self.b.create_block();
                    self.b.brif(ge_query, remove_bb, &[], done_bb, &[]);
                    self.b.switch_to_block(remove_bb);
                    self.emit_btree_remove_at(map_ptr, &bt, last_leaf, last_idx, zero64, Some(k_slot), v_slot, dealloc_fn)?;
                    if !self.dead() {
                        let key = self.read(Place::Mem(k_slot, None), bt.k_ty)?;
                        let value = self.read(Place::Mem(v_slot, None), bt.v_ty)?;
                        self.emit_btree_insert_raw(new_slot, &bt, key, value, BTreeInsert::ReplaceEntry, expr)?
                            .ok_or(Error::Unsupported("BTreeMap split_off insert", expr))?;
                        if !self.dead() {
                            self.b.jump(loop_hdr, &[]);
                        }
                    }
                    self.b.switch_to_block(done_bb);
                    return self.canonical_owned(new_slot, ret_ty).map(Some);
                }
                "iter" | "iter_mut" | "into_iter" | "keys" | "values" | "values_mut" if values.len() == 1 => {
                    return self.emit_btree_iter_init(map_ptr, &bt, ret_ty, expr);
                }
                "entry" if values.len() == 2 && values[1].1 == bt.k_ty => {
                    if let Some(el) = self.btree_entry_layout(ret_ty)? {
                        let k_slot = self.slot(bt.k_size.max(1), bt.k_align)?;
                        self.store(Place::Mem(k_slot, None), values[1].0, bt.k_ty)?;
                        let k_ref_ty = self.world.tys.reference(bt.k_ty, false);
                        let Some((found, hit_node, hit_idx, hit_h)) =
                            self.emit_btree_find(map_ptr, &bt, V::Scalar(k_slot), k_ref_ty, expr)?
                        else {
                            return Ok(None);
                        };
                        let dest = self.dest(ret_ty)?;
                        let occ_bb = self.b.create_block();
                        let vac_bb = self.b.create_block();
                        let done_bb = self.b.create_block();
                        self.b.brif(found, occ_bb, &[], vac_bb, &[]);

                        self.b.switch_to_block(occ_bb);
                        if self.needs_drop(bt.k_ty)? {
                            let pad = self.cleanup_pad()?;
                            self.drop_glue(k_slot, bt.k_ty, pad)?;
                        }
                        if !self.dead() {
                            let ov = self.btree_occupied(&el.occupied, map_ptr, hit_node, hit_h, hit_idx)?;
                            let ev = self.construct(ret_ty, el.occ_v, &[ov])?;
                            if let Some(d) = dest {
                                self.store(d, ev, ret_ty)?;
                            }
                            self.b.jump(done_bb, &[]);
                        }

                        self.b.switch_to_block(vac_bb);
                        let vlay = self.lay(el.vac_ty)?;
                        let vslot = self.slot(vlay.size.max(1), vlay.align.max(1))?;
                        let vk_dst = self.ptr_add(vslot, el.vac_key_off);
                        self.btree_copy_one(vk_dst, k_slot, bt.k_size);
                        self.b.store(MemFlags::aligned(8), map_ptr, vslot, el.vac_map_off as i32);
                        let null_p = self.b.iconst(Type::Ptr, 0);
                        let has_node = self.b.icmp(IntCC::Ne, hit_node, null_p);
                        let h_some_bb = self.b.create_block();
                        let h_none_bb = self.b.create_block();
                        let h_done_bb = self.b.create_block();
                        let vh_addr = self.ptr_add(vslot, el.vac_handle_off);
                        self.b.brif(has_node, h_some_bb, &[], h_none_bb, &[]);

                        self.b.switch_to_block(h_some_bb);
                        let hlay = self.lay(el.vac_inner_handle_ty)?;
                        let hslot = self.slot(hlay.size.max(1), hlay.align.max(1))?;
                        let zero64 = self.b.iconst(Type::I64, 0);
                        self.b.store(MemFlags::aligned(8), hit_node, hslot, el.vac_node_off as i32);
                        self.b.store(MemFlags::aligned(8), zero64, hslot, el.vac_height_off as i32);
                        self.b.store(MemFlags::aligned(8), hit_idx, hslot, el.vac_idx_off as i32);
                        let hv = self.canonical_owned(hslot, el.vac_inner_handle_ty)?;
                        let hs = self.construct(el.vac_handle_ty, el.vac_opt_some_v, &[hv])?;
                        self.store(Place::Mem(vh_addr, None), hs, el.vac_handle_ty)?;
                        self.b.jump(h_done_bb, &[]);

                        self.b.switch_to_block(h_none_bb);
                        let hn = self.construct(el.vac_handle_ty, el.vac_opt_none_v, &[])?;
                        self.store(Place::Mem(vh_addr, None), hn, el.vac_handle_ty)?;
                        self.b.jump(h_done_bb, &[]);

                        self.b.switch_to_block(h_done_bb);
                        let vv = self.canonical_owned(vslot, el.vac_ty)?;
                        let ev = self.construct(ret_ty, el.vac_v, &[vv])?;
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
                }
                "extend" if values.len() == 2 && ret_ty == Tys::UNIT => {
                    if let Some(opt_def) = self.world.prelude_def("Option", true)
                        && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
                    {
                        let mut it_val = values[1].0;
                        let mut it_ty = values[1].1;
                        if self.iter_item_ty(it_ty)?.is_none() {
                            if self.world.tys.kind(it_ty) == K::Adt
                                && self.world.path_small(self.world.tys.a(it_ty)) == "alloc::vec::Vec"
                                && let Some(def) = self
                                    .world
                                    .path_def("alloc::vec::into_iter::IntoIter")
                                    .or_else(|| self.world.ext_def_by_path("alloc::vec::into_iter::IntoIter"))
                            {
                                let args = self.world.tys.args_small(it_ty);
                                let dst = self.world.tys.adt(def, &args);
                                if let Some(iter) = self.try_lower_into_iter_val(it_val, it_ty, dst)? {
                                    it_val = iter;
                                    it_ty = dst;
                                }
                            } else if let Some(bt2) = self.btree_map_layout(it_ty)? {
                                let p2 = self.spill(it_val, it_ty)?;
                                let mp2 = self.place_addr(p2, it_ty, expr)?;
                                if let Some(ii_def) = self
                                    .world
                                    .path_def("alloc::collections::btree::map::IntoIter")
                                    .or_else(|| self.world.ext_def_by_path("alloc::collections::btree::map::IntoIter"))
                                {
                                    let args = self.world.tys.args_of(it_ty).to_vec();
                                    let dst_it = self.world.tys.adt(ii_def, &args);
                                    if let Some(iv) = self.emit_btree_iter_init(mp2, &bt2, dst_it, expr)? {
                                        it_val = iv;
                                        it_ty = dst_it;
                                    }
                                }
                            } else if self.world.tys.kind(it_ty).is_ref() {
                                let inner2 = self.world.tys.inner(it_ty);
                                if let Some(bt2) = self.btree_map_layout(inner2)?
                                    && let Some(it_def) = self
                                        .world
                                        .path_def("alloc::collections::btree::map::Iter")
                                        .or_else(|| self.world.ext_def_by_path("alloc::collections::btree::map::Iter"))
                                {
                                    let mp2 = self.scalar(it_val, it_ty)?;
                                    let dst_it = self.world.tys.adt(it_def, &[bt2.k_ty, bt2.v_ty]);
                                    if let Some(iv) = self.emit_btree_iter_init(mp2, &bt2, dst_it, expr)? {
                                        it_val = iv;
                                        it_ty = dst_it;
                                    }
                                }
                            }
                        }
                        if let Some(item_ty) = self.iter_item_ty(it_ty)?
                            && self.world.tys.kind(item_ty) == K::Tuple
                            && self.world.tys.args_of(item_ty).len() == 2
                        {
                            let ik = self.world.tys.arg(item_ty, 0);
                            let iv_ty = self.world.tys.arg(item_ty, 1);
                            let direct_kv = ik == bt.k_ty && iv_ty == bt.v_ty;
                            let ref_kv = self.world.tys.kind(ik) == K::Ref
                                && self.world.tys.inner(ik) == bt.k_ty
                                && self.world.tys.kind(iv_ty) == K::Ref
                                && self.world.tys.inner(iv_ty) == bt.v_ty
                                && self.is_bitwise_copy(bt.k_ty)
                                && self.is_bitwise_copy(bt.v_ty);
                            if (direct_kv || ref_kv)
                                && self.alloc_import("__rust_alloc").is_some()
                                && self.btree_can_cmp_key(bt.k_ty, bt.k_ty)?
                            {
                                let it_place = self.spill(it_val, it_ty)?;
                                let it_addr = self.place_addr(it_place, it_ty, expr)?;
                                let opt_item_ty = self.world.tys.adt(opt_def, &[item_ty]);
                                let opt_v_ty = self.world.tys.adt(opt_def, &[bt.v_ty]);
                                let hdr = self.b.create_block();
                                let body = self.b.create_block();
                                let done = self.b.create_block();
                                self.b.jump(hdr, &[]);
                                self.b.switch_to_block(hdr);
                                let Some(next_opt) = self.emit_iter_next(it_addr, it_ty, opt_item_ty, expr)? else {
                                    return Ok(None);
                                };
                                let np = self.spill(next_opt, opt_item_ty)?;
                                let Some(is_some) = self.variant_test(np, opt_item_ty, some_v)? else {
                                    return Ok(None);
                                };
                                self.b.brif(is_some, body, &[], done, &[]);
                                self.b.switch_to_block(body);
                                let tup_p = self.project_field_any(np, opt_item_ty, some_v, 0, expr)?;
                                let k_p = self.project_field_any(tup_p, item_ty, NONE, 0, expr)?;
                                let v_p = self.project_field_any(tup_p, item_ty, NONE, 1, expr)?;
                                let (kv, vv) = if direct_kv {
                                    (self.read(k_p, bt.k_ty)?, self.read(v_p, bt.v_ty)?)
                                } else {
                                    let kr = self.read(k_p, ik)?;
                                    let vr = self.read(v_p, iv_ty)?;
                                    let kptr = self.scalar(kr, ik)?;
                                    let vptr = self.scalar(vr, iv_ty)?;
                                    (
                                        self.read(Place::Mem(kptr, None), bt.k_ty)?,
                                        self.read(Place::Mem(vptr, None), bt.v_ty)?,
                                    )
                                };
                                let Some(old_opt) = self.emit_btree_insert(map_ptr, &bt, kv, vv, opt_v_ty, expr)? else {
                                    return Ok(None);
                                };
                                if self.needs_drop(opt_v_ty)? {
                                    let op = self.spill(old_opt, opt_v_ty)?;
                                    let oaddr = self.place_addr(op, opt_v_ty, expr)?;
                                    let pad = self.cleanup_pad()?;
                                    self.drop_glue(oaddr, opt_v_ty, pad)?;
                                }
                                if !self.dead() {
                                    self.b.jump(hdr, &[]);
                                }
                                self.b.switch_to_block(done);
                                if self.needs_drop(it_ty)? {
                                    let pad = self.cleanup_pad()?;
                                    self.drop_glue(it_addr, it_ty, pad)?;
                                }
                                return Ok(Some(V::Zst));
                            }
                        }
                    }
                }
                "range" | "range_mut" if values.len() == 2 => {
                    return self.emit_btree_range_init(map_ptr, &bt, values[1].0, values[1].1, ret_ty, expr);
                }
                "get_key_value" if values.len() == 2 => {
                    if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(ret_ty)) {
                        return Ok(None);
                    }
                    let opt_def = self.world.tys.a(ret_ty);
                    let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
                        return Ok(None);
                    };
                    let Some(none_v) = self.adt_variant_by_name(opt_def, "None") else {
                        return Ok(None);
                    };
                    let tup_ty = self.world.tys.arg(ret_ty, 0);
                    if self.world.tys.kind(tup_ty) != K::Tuple || self.world.tys.args_of(tup_ty).len() != 2 {
                        return Ok(None);
                    }
                    let tup_lay = self.lay(tup_ty)?;
                    let k_ref_ty = self.world.tys.arg(tup_ty, 0);
                    let v_ref_ty = self.world.tys.arg(tup_ty, 1);
                    let Some((found, leaf, idx, _)) = self.emit_btree_find(map_ptr, &bt, values[1].0, values[1].1, expr)? else {
                        return Ok(None);
                    };
                    let dest = self.dest(ret_ty)?;
                    let some_bb = self.b.create_block();
                    let none_bb = self.b.create_block();
                    let done_bb = self.b.create_block();
                    self.b.brif(found, some_bb, &[], none_bb, &[]);
                    self.b.switch_to_block(some_bb);
                    let kp = self.btree_elem_ptr(leaf, bt.keys_off, bt.k_size, idx);
                    let vp = self.btree_elem_ptr(leaf, bt.vals_off, bt.v_size, idx);
                    let tslot = self.slot(tup_lay.size, tup_lay.align)?;
                    let t0 = self.ptr_add(tslot, tup_lay.offsets[0]);
                    self.store(Place::Mem(t0, None), V::Scalar(kp), k_ref_ty)?;
                    let t1 = self.ptr_add(tslot, tup_lay.offsets[1]);
                    self.store(Place::Mem(t1, None), V::Scalar(vp), v_ref_ty)?;
                    let tup_v = self.read(Place::Mem(tslot, None), tup_ty)?;
                    let sv = self.construct(ret_ty, some_v, &[tup_v])?;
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
                "pop_first" | "pop_last" if values.len() == 1 => {
                    return self.emit_btree_pop_edge(map_ptr, &bt, name == "pop_last", ret_ty);
                }
                "first_key_value" | "last_key_value" | "first_entry" | "last_entry" if values.len() == 1 => {
                    if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(ret_ty)) {
                        return Ok(None);
                    }
                    let opt_def = self.world.tys.a(ret_ty);
                    let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
                        return Ok(None);
                    };
                    let Some(none_v) = self.adt_variant_by_name(opt_def, "None") else {
                        return Ok(None);
                    };
                    let payload = self.world.tys.arg(ret_ty, 0);
                    let occupied = if matches!(name.as_str(), "first_entry" | "last_entry") {
                        let Some((entry_bt, layout)) = self.btree_occupied_entry_layout(payload)? else {
                            return Ok(None);
                        };
                        if entry_bt.k_ty != bt.k_ty || entry_bt.v_ty != bt.v_ty {
                            return Ok(None);
                        }
                        Some(layout)
                    } else {
                        if self.world.tys.kind(payload) != K::Tuple || self.world.tys.args_of(payload).len() != 2 {
                            return Ok(None);
                        }
                        None
                    };
                    let len = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.length_off as i32);
                    let zero = self.b.iconst(Type::I64, 0);
                    let one = self.b.iconst(Type::I64, 1);
                    let empty = self.b.icmp(IntCC::Eq, len, zero);
                    let dest = self.dest(ret_ty)?;
                    let none_bb = self.b.create_block();
                    let some_bb = self.b.create_block();
                    let done_bb = self.b.create_block();
                    self.b.brif(empty, none_bb, &[], some_bb, &[]);
                    self.b.switch_to_block(none_bb);
                    let nv = self.construct(ret_ty, none_v, &[])?;
                    if let Some(d) = dest {
                        self.store(d, nv, ret_ty)?;
                    }
                    self.b.jump(done_bb, &[]);
                    self.b.switch_to_block(some_bb);
                    let root = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, bt.root_node_off as i32);
                    let height = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.root_height_off as i32);
                    let (leaf, idx) = if matches!(name.as_str(), "first_key_value" | "first_entry") {
                        (self.btree_first_leaf(root, height, &bt), zero)
                    } else {
                        let l = self.btree_last_leaf(root, height, &bt);
                        let llen = self.btree_load_len(l, &bt);
                        (l, self.b.binary(BinaryOp::Isub, llen, one))
                    };
                    let item = if let Some(layout) = occupied {
                        self.btree_occupied(&layout, map_ptr, leaf, zero, idx)?
                    } else {
                        let kp = self.btree_elem_ptr(leaf, bt.keys_off, bt.k_size, idx);
                        let vp = self.btree_elem_ptr(leaf, bt.vals_off, bt.v_size, idx);
                        let lay = self.lay(payload)?;
                        let slot = self.slot(lay.size, lay.align)?;
                        let key_ty = self.world.tys.arg(payload, 0);
                        let value_ty = self.world.tys.arg(payload, 1);
                        self.store_at(slot, lay.offsets[0], V::Scalar(kp), key_ty)?;
                        self.store_at(slot, lay.offsets[1], V::Scalar(vp), value_ty)?;
                        self.read(Place::Mem(slot, None), payload)?
                    };
                    let sv = self.construct(ret_ty, some_v, &[item])?;
                    if let Some(d) = dest {
                        self.store(d, sv, ret_ty)?;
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

        if let Some((map_off, map_ty, bt)) = self.btree_set_layout(inner_ty)? {
            let recv_base = self.scalar(values[0].0, recv_ty)?;
            let map_ptr = self.ptr_add(recv_base, map_off);
            match name.as_str() {
                "pop_first" | "pop_last" if values.len() == 1 => {
                    return self.emit_btree_pop_edge(map_ptr, &bt, name == "pop_last", ret_ty);
                }
                "range" if values.len() == 2 => {
                    return self.emit_btree_range_init(map_ptr, &bt, values[1].0, values[1].1, ret_ty, expr);
                }
                "append"
                    if values.len() == 2 && ret_ty == Tys::UNIT && self.world.tys.kind(recv_ty) == K::RefMut && values[1].1 == recv_ty =>
                {
                    let other = self.scalar(values[1].0, recv_ty)?;
                    let other_map = self.ptr_add(other, map_off);
                    return self.emit_btree_append(map_ptr, other_map, &bt, expr);
                }
                "is_subset" | "is_disjoint" if values.len() == 2 && values[1].1 == recv_ty && ret_ty == Tys::BOOL => {
                    let other = self.scalar(values[1].0, recv_ty)?;
                    let other_map = self.ptr_add(other, map_off);
                    return self.emit_btree_set_relation(map_ptr, other_map, &bt, name == "is_disjoint", expr);
                }
                "union" if values.len() == 2 && values[1].1 == recv_ty => {
                    let Some(layout) = self.btree_union_layout(ret_ty)? else {
                        return Ok(None);
                    };
                    let Some(none) = self.adt_variant_by_name(self.world.tys.a(layout.peeked), "None") else {
                        return Ok(None);
                    };
                    let other = self.scalar(values[1].0, recv_ty)?;
                    let other_map = self.ptr_add(other, map_off);
                    let Some(left) = self.emit_btree_iter_init(map_ptr, &bt, layout.iter_ty, expr)? else {
                        return Ok(None);
                    };
                    let Some(right) = self.emit_btree_iter_init(other_map, &bt, layout.iter_ty, expr)? else {
                        return Ok(None);
                    };
                    let empty = self.construct(layout.peeked, none, &[])?;
                    let inner = self.construct(layout.inner, NONE, &[left, right, empty])?;
                    return self.construct(ret_ty, NONE, &[inner]).map(Some);
                }
                "intersection" | "difference" if values.len() == 2 && values[1].1 == recv_ty => {
                    let Some(layout) = self.btree_search_layout(ret_ty)? else {
                        return Ok(None);
                    };
                    if self.world.tys.inner(layout.set_ref_ty) != inner_ty {
                        return Ok(None);
                    }
                    let other = self.scalar(values[1].0, values[1].1)?;
                    let (source, target) = if layout.difference {
                        (map_ptr, other)
                    } else {
                        let other_map = self.ptr_add(other, map_off);
                        let left_len = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.length_off as i32);
                        let right_len = self.b.load(Type::I64, MemFlags::aligned(8), other_map, bt.length_off as i32);
                        let swap = self.b.icmp(IntCC::Ugt, left_len, right_len);
                        (self.b.select(swap, other_map, map_ptr), self.b.select(swap, recv_base, other))
                    };
                    let Some(iter) = self.emit_btree_iter_init(source, &bt, layout.iter_ty, expr)? else {
                        return Ok(None);
                    };
                    let search = self.construct(layout.inner_ty, layout.search, &[iter, V::Scalar(target)])?;
                    return self.construct(ret_ty, NONE, &[search]).map(Some);
                }
                "len" if values.len() == 1 && ret_ty == Tys::USIZE => {
                    let len = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.length_off as i32);
                    return Ok(Some(V::Scalar(len)));
                }
                "is_empty" if values.len() == 1 && ret_ty == Tys::BOOL => {
                    let len = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.length_off as i32);
                    let zero = self.b.iconst(Type::I64, 0);
                    return Ok(Some(V::Scalar(self.b.icmp(IntCC::Eq, len, zero))));
                }
                "contains" if values.len() == 2 && ret_ty == Tys::BOOL => {
                    let Some((found, _, _, _)) = self.emit_btree_find(map_ptr, &bt, values[1].0, values[1].1, expr)? else {
                        return Ok(None);
                    };
                    return Ok(Some(V::Scalar(found)));
                }
                "get" if values.len() == 2 => {
                    return self.emit_btree_get(map_ptr, &bt, values[1], (bt.keys_off, bt.k_size), ret_ty, expr);
                }
                "extend" if values.len() == 2 && ret_ty == Tys::UNIT => {
                    if let Some(opt_def) = self.world.prelude_def("Option", true)
                        && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
                    {
                        let mut it_val = values[1].0;
                        let mut it_ty = values[1].1;
                        if let Some((vptr_off, vcap_off, vlen_off, velem)) = self.vec_field_offsets(it_ty)?
                            && velem == bt.k_ty
                            && self.alloc_import("__rust_alloc").is_some()
                            && self.btree_can_cmp_key(bt.k_ty, bt.k_ty)?
                        {
                            let vp = self.spill(it_val, it_ty)?;
                            let va = self.place_addr(vp, it_ty, expr)?;
                            let dp = self.b.load(Type::Ptr, MemFlags::aligned(8), va, vptr_off as i32);
                            let cap = self.b.load(Type::I64, MemFlags::aligned(8), va, vcap_off as i32);
                            let len = self.b.load(Type::I64, MemFlags::aligned(8), va, vlen_off as i32);
                            let zero = self.b.iconst(Type::I64, 0);
                            let one = self.b.iconst(Type::I64, 1);
                            let iv = self.b.declare_var(Type::I64);
                            self.b.def_var(iv, zero);
                            let opt_v_ty = self.world.tys.adt(opt_def, &[bt.v_ty]);
                            let hdr = self.b.create_block();
                            let body = self.b.create_block();
                            let done = self.b.create_block();
                            self.b.jump(hdr, &[]);
                            self.b.switch_to_block(hdr);
                            let i = self.b.use_var(iv);
                            let more = self.b.icmp(IntCC::Ult, i, len);
                            self.b.brif(more, body, &[], done, &[]);
                            self.b.switch_to_block(body);
                            let es = self.b.iconst(Type::I64, bt.k_size as u128);
                            let e_off = self.b.binary(BinaryOp::Imul, i, es);
                            let e_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, e_off);
                            let ep = self.b.binary(BinaryOp::Iadd, dp, e_off_p);
                            let kv = self.read(Place::Mem(ep, None), bt.k_ty)?;
                            let Some(_) = self.emit_btree_insert(map_ptr, &bt, kv, V::Zst, opt_v_ty, expr)? else {
                                return Ok(None);
                            };
                            let next_iv = self.b.binary(BinaryOp::Iadd, i, one);
                            self.b.def_var(iv, next_iv);
                            self.b.jump(hdr, &[]);
                            self.b.switch_to_block(done);
                            if bt.k_size > 0
                                && let Some(dealloc_fn) = self.alloc_import("__rust_dealloc")
                            {
                                let has_cap = self.b.icmp(IntCC::Ne, cap, zero);
                                let free_bb = self.b.create_block();
                                let end_bb = self.b.create_block();
                                self.b.brif(has_cap, free_bb, &[], end_bb, &[]);
                                self.b.switch_to_block(free_bb);
                                let es = self.b.iconst(Type::I64, bt.k_size as u128);
                                let bytes = self.b.binary(BinaryOp::Imul, cap, es);
                                let al = self.b.iconst(Type::I64, bt.k_align.max(1) as u128);
                                self.b.call(dealloc_fn, &[dp, bytes, al], &[]);
                                self.b.jump(end_bb, &[]);
                                self.b.switch_to_block(end_bb);
                            }
                            return Ok(Some(V::Zst));
                        }
                        if self.world.tys.kind(it_ty) == K::Array
                            && self.world.tys.inner(it_ty) == bt.k_ty
                            && self.alloc_import("__rust_alloc").is_some()
                            && self.btree_can_cmp_key(bt.k_ty, bt.k_ty)?
                        {
                            let count = self.world.tys.b(it_ty) as u64;
                            let ap = self.spill(it_val, it_ty)?;
                            let aa = self.place_addr(ap, it_ty, expr)?;
                            let opt_v_ty = self.world.tys.adt(opt_def, &[bt.v_ty]);
                            for idx in 0..count {
                                let ep = self.ptr_add(aa, idx * bt.k_size);
                                let kv = self.read(Place::Mem(ep, None), bt.k_ty)?;
                                let Some(_) = self.emit_btree_insert(map_ptr, &bt, kv, V::Zst, opt_v_ty, expr)? else {
                                    return Ok(None);
                                };
                            }
                            return Ok(Some(V::Zst));
                        }
                        if self.iter_item_ty(it_ty)?.is_none()
                            && let Some(tr) = self.world.prelude_def("IntoIterator", true)
                            && let Some(hash) = self.world.def_hash.get(&tr).copied()
                            && let Some(dst) = self.world.normalize(hash, it_ty, "IntoIter")
                            && let Some(iter) = self.try_lower_into_iter_val(it_val, it_ty, dst)?
                        {
                            it_val = iter;
                            it_ty = dst;
                        }
                        if let Some(item_ty) = self.iter_item_ty(it_ty)? {
                            let direct_k = item_ty == bt.k_ty;
                            let ref_k = self.world.tys.kind(item_ty) == K::Ref
                                && self.world.tys.inner(item_ty) == bt.k_ty
                                && self.is_bitwise_copy(bt.k_ty);
                            if (direct_k || ref_k)
                                && self.alloc_import("__rust_alloc").is_some()
                                && self.btree_can_cmp_key(bt.k_ty, bt.k_ty)?
                            {
                                let it_place = self.spill(it_val, it_ty)?;
                                let it_addr = self.place_addr(it_place, it_ty, expr)?;
                                let opt_item_ty = self.world.tys.adt(opt_def, &[item_ty]);
                                let opt_v_ty = self.world.tys.adt(opt_def, &[bt.v_ty]);
                                let hdr = self.b.create_block();
                                let body = self.b.create_block();
                                let done = self.b.create_block();
                                self.b.jump(hdr, &[]);
                                self.b.switch_to_block(hdr);
                                let Some(next_opt) = self.emit_iter_next(it_addr, it_ty, opt_item_ty, expr)? else {
                                    return Ok(None);
                                };
                                let np = self.spill(next_opt, opt_item_ty)?;
                                let Some(is_some) = self.variant_test(np, opt_item_ty, some_v)? else {
                                    return Ok(None);
                                };
                                self.b.brif(is_some, body, &[], done, &[]);
                                self.b.switch_to_block(body);
                                let kp = self.project_field_any(np, opt_item_ty, some_v, 0, expr)?;
                                let kv = if direct_k {
                                    self.read(kp, bt.k_ty)?
                                } else {
                                    let kr = self.read(kp, item_ty)?;
                                    let kptr = self.scalar(kr, item_ty)?;
                                    self.read(Place::Mem(kptr, None), bt.k_ty)?
                                };
                                let Some(_) = self.emit_btree_insert(map_ptr, &bt, kv, V::Zst, opt_v_ty, expr)? else {
                                    return Ok(None);
                                };
                                if !self.dead() {
                                    self.b.jump(hdr, &[]);
                                }
                                self.b.switch_to_block(done);
                                if self.needs_drop(it_ty)? {
                                    let pad = self.cleanup_pad()?;
                                    self.drop_glue(it_addr, it_ty, pad)?;
                                }
                                return Ok(Some(V::Zst));
                            }
                        }
                    }
                }
                "insert" if values.len() == 2 && values[1].1 == bt.k_ty && ret_ty == Tys::BOOL => {
                    let Some(opt_def) = self.world.prelude_def("Option", true) else {
                        return Ok(None);
                    };
                    let Some(none_v) = self.adt_variant_by_name(opt_def, "None") else {
                        return Ok(None);
                    };
                    let opt_v_ty = self.world.tys.adt(opt_def, &[bt.v_ty]);
                    let Some(res) = self.emit_btree_insert(map_ptr, &bt, values[1].0, V::Zst, opt_v_ty, expr)? else {
                        return Ok(None);
                    };
                    let p = self.spill(res, opt_v_ty)?;
                    let is_new = self
                        .variant_test(p, opt_v_ty, none_v)?
                        .unwrap_or_else(|| self.b.iconst(Type::I8, 0));
                    return Ok(Some(V::Scalar(is_new)));
                }
                "remove" if values.len() == 2 && ret_ty == Tys::BOOL => {
                    let Some(opt_def) = self.world.prelude_def("Option", true) else {
                        return Ok(None);
                    };
                    let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
                        return Ok(None);
                    };
                    let opt_v_ty = self.world.tys.adt(opt_def, &[bt.v_ty]);
                    let Some(res) = self.emit_btree_remove(map_ptr, &bt, values[1].0, values[1].1, opt_v_ty, expr)? else {
                        return Ok(None);
                    };
                    let p = self.spill(res, opt_v_ty)?;
                    let removed = self
                        .variant_test(p, opt_v_ty, some_v)?
                        .unwrap_or_else(|| self.b.iconst(Type::I8, 0));
                    return Ok(Some(V::Scalar(removed)));
                }
                "first" | "last" if values.len() == 1 => {
                    if self.world.tys.kind(ret_ty) != K::Adt || self.world.prelude_def("Option", true) != Some(self.world.tys.a(ret_ty)) {
                        return Ok(None);
                    }
                    let opt_def = self.world.tys.a(ret_ty);
                    let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") else {
                        return Ok(None);
                    };
                    let Some(none_v) = self.adt_variant_by_name(opt_def, "None") else {
                        return Ok(None);
                    };
                    let len = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.length_off as i32);
                    let zero = self.b.iconst(Type::I64, 0);
                    let one = self.b.iconst(Type::I64, 1);
                    let empty = self.b.icmp(IntCC::Eq, len, zero);
                    let dest = self.dest(ret_ty)?;
                    let none_bb = self.b.create_block();
                    let some_bb = self.b.create_block();
                    let done_bb = self.b.create_block();
                    self.b.brif(empty, none_bb, &[], some_bb, &[]);
                    self.b.switch_to_block(none_bb);
                    let nv = self.construct(ret_ty, none_v, &[])?;
                    if let Some(d) = dest {
                        self.store(d, nv, ret_ty)?;
                    }
                    self.b.jump(done_bb, &[]);
                    self.b.switch_to_block(some_bb);
                    let root = self.b.load(Type::Ptr, MemFlags::aligned(8), map_ptr, bt.root_node_off as i32);
                    let height = self.b.load(Type::I64, MemFlags::aligned(8), map_ptr, bt.root_height_off as i32);
                    let (leaf, idx) = if name == "first" {
                        (self.btree_first_leaf(root, height, &bt), zero)
                    } else {
                        let l = self.btree_last_leaf(root, height, &bt);
                        let llen = self.btree_load_len(l, &bt);
                        (l, self.b.binary(BinaryOp::Isub, llen, one))
                    };
                    let kp = self.btree_elem_ptr(leaf, bt.keys_off, bt.k_size, idx);
                    let sv = self.construct(ret_ty, some_v, &[V::Scalar(kp)])?;
                    if let Some(d) = dest {
                        self.store(d, sv, ret_ty)?;
                    }
                    self.b.jump(done_bb, &[]);
                    self.b.switch_to_block(done_bb);
                    return match dest {
                        Some(d) => self.read(d, ret_ty).map(Some),
                        None => Ok(Some(V::Zst)),
                    };
                }
                "clear" if values.len() == 1 && ret_ty == Tys::UNIT => {
                    let pad = self.cleanup_pad()?;
                    let mut state = super::stdlib::DropState::new(pad);
                    if self.emit_btree_clear(map_ptr, &bt, &mut state)? {
                        return Ok(Some(V::Zst));
                    }
                }
                "iter" | "into_iter" if values.len() == 1 => {
                    return self.emit_btree_iter_init(map_ptr, &bt, ret_ty, expr);
                }
                "retain" if values.len() == 2 && ret_ty == Tys::UNIT => {
                    return self.emit_btree_retain(map_ptr, map_ty, &bt, values[1], true, expr);
                }
                "extend" if values.len() == 2 && ret_ty == Tys::UNIT => {
                    if let Some(opt_def) = self.world.prelude_def("Option", true)
                        && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some")
                    {
                        let it_val = values[1].0;
                        let it_ty = values[1].1;
                        if let Some((vptr_off, vcap_off, vlen_off, velem)) = self.vec_field_offsets(it_ty)?
                            && velem == bt.k_ty
                            && self.alloc_import("__rust_alloc").is_some()
                            && self.btree_can_cmp_key(bt.k_ty, bt.k_ty)?
                        {
                            let vp = self.spill(it_val, it_ty)?;
                            let va = self.place_addr(vp, it_ty, expr)?;
                            let dp = self.b.load(Type::Ptr, MemFlags::aligned(8), va, vptr_off as i32);
                            let cap = self.b.load(Type::I64, MemFlags::aligned(8), va, vcap_off as i32);
                            let len = self.b.load(Type::I64, MemFlags::aligned(8), va, vlen_off as i32);
                            let zero = self.b.iconst(Type::I64, 0);
                            let one = self.b.iconst(Type::I64, 1);
                            let iv = self.b.declare_var(Type::I64);
                            self.b.def_var(iv, zero);
                            let opt_v_ty = self.world.tys.adt(opt_def, &[bt.v_ty]);
                            let hdr = self.b.create_block();
                            let body = self.b.create_block();
                            let done = self.b.create_block();
                            self.b.jump(hdr, &[]);
                            self.b.switch_to_block(hdr);
                            let i = self.b.use_var(iv);
                            let more = self.b.icmp(IntCC::Ult, i, len);
                            self.b.brif(more, body, &[], done, &[]);
                            self.b.switch_to_block(body);
                            let es = self.b.iconst(Type::I64, bt.k_size as u128);
                            let e_off = self.b.binary(BinaryOp::Imul, i, es);
                            let e_off_p = self.b.cast(CastOp::Bitcast, Type::Ptr, e_off);
                            let ep = self.b.binary(BinaryOp::Iadd, dp, e_off_p);
                            let kv = self.read(Place::Mem(ep, None), bt.k_ty)?;
                            let Some(_) = self.emit_btree_insert(map_ptr, &bt, kv, V::Zst, opt_v_ty, expr)? else {
                                return Ok(None);
                            };
                            let next_iv = self.b.binary(BinaryOp::Iadd, i, one);
                            self.b.def_var(iv, next_iv);
                            self.b.jump(hdr, &[]);
                            self.b.switch_to_block(done);
                            if bt.k_size > 0
                                && let Some(dealloc_fn) = self.alloc_import("__rust_dealloc")
                            {
                                let has_cap = self.b.icmp(IntCC::Ne, cap, zero);
                                let free_bb = self.b.create_block();
                                let end_bb = self.b.create_block();
                                self.b.brif(has_cap, free_bb, &[], end_bb, &[]);
                                self.b.switch_to_block(free_bb);
                                let es = self.b.iconst(Type::I64, bt.k_size as u128);
                                let bytes = self.b.binary(BinaryOp::Imul, cap, es);
                                let al = self.b.iconst(Type::I64, bt.k_align.max(1) as u128);
                                self.b.call(dealloc_fn, &[dp, bytes, al], &[]);
                                self.b.jump(end_bb, &[]);
                                self.b.switch_to_block(end_bb);
                            }
                            return Ok(Some(V::Zst));
                        }
                        if self.world.tys.kind(it_ty) == K::Array
                            && self.world.tys.inner(it_ty) == bt.k_ty
                            && self.alloc_import("__rust_alloc").is_some()
                            && self.btree_can_cmp_key(bt.k_ty, bt.k_ty)?
                        {
                            let count = self.world.tys.b(it_ty) as u64;
                            let ap = self.spill(it_val, it_ty)?;
                            let aa = self.place_addr(ap, it_ty, expr)?;
                            let opt_v_ty = self.world.tys.adt(opt_def, &[bt.v_ty]);
                            for idx in 0..count {
                                let ep = self.ptr_add(aa, idx * bt.k_size);
                                let kv = self.read(Place::Mem(ep, None), bt.k_ty)?;
                                let Some(_) = self.emit_btree_insert(map_ptr, &bt, kv, V::Zst, opt_v_ty, expr)? else {
                                    return Ok(None);
                                };
                            }
                            return Ok(Some(V::Zst));
                        }
                        if let Some(item_ty) = self.iter_item_ty(it_ty)? {
                            let direct_k = item_ty == bt.k_ty;
                            let ref_k = self.world.tys.kind(item_ty) == K::Ref
                                && self.world.tys.inner(item_ty) == bt.k_ty
                                && self.is_bitwise_copy(bt.k_ty);
                            if (direct_k || ref_k)
                                && self.alloc_import("__rust_alloc").is_some()
                                && self.btree_can_cmp_key(bt.k_ty, bt.k_ty)?
                            {
                                let it_place = self.spill(it_val, it_ty)?;
                                let it_addr = self.place_addr(it_place, it_ty, expr)?;
                                let opt_item_ty = self.world.tys.adt(opt_def, &[item_ty]);
                                let opt_v_ty = self.world.tys.adt(opt_def, &[bt.v_ty]);
                                let hdr = self.b.create_block();
                                let body = self.b.create_block();
                                let done = self.b.create_block();
                                self.b.jump(hdr, &[]);
                                self.b.switch_to_block(hdr);
                                let Some(next_opt) = self.emit_iter_next(it_addr, it_ty, opt_item_ty, expr)? else {
                                    return Ok(None);
                                };
                                let np = self.spill(next_opt, opt_item_ty)?;
                                let Some(is_some) = self.variant_test(np, opt_item_ty, some_v)? else {
                                    return Ok(None);
                                };
                                self.b.brif(is_some, body, &[], done, &[]);
                                self.b.switch_to_block(body);
                                let elem_p = self.project_field_any(np, opt_item_ty, some_v, 0, expr)?;
                                let kv = if direct_k {
                                    self.read(elem_p, bt.k_ty)?
                                } else {
                                    let kr = self.read(elem_p, item_ty)?;
                                    let kptr = self.scalar(kr, item_ty)?;
                                    self.read(Place::Mem(kptr, None), bt.k_ty)?
                                };
                                let Some(_) = self.emit_btree_insert(map_ptr, &bt, kv, V::Zst, opt_v_ty, expr)? else {
                                    return Ok(None);
                                };
                                if !self.dead() {
                                    self.b.jump(hdr, &[]);
                                }
                                self.b.switch_to_block(done);
                                if self.needs_drop(it_ty)? {
                                    let pad = self.cleanup_pad()?;
                                    self.drop_glue(it_addr, it_ty, pad)?;
                                }
                                return Ok(Some(V::Zst));
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        if self.world.tys.kind(recv_ty).is_ref()
            && let Some(il) = self.btree_iter_layout(self.world.tys.inner(recv_ty))?
        {
            match name.as_str() {
                "len" if values.len() == 1 && ret_ty == Tys::USIZE => {
                    let iter_ptr = self.scalar(values[0].0, recv_ty)?;
                    let len = self.b.load(Type::I64, MemFlags::aligned(8), iter_ptr, il.length_off as i32);
                    return Ok(Some(V::Scalar(len)));
                }
                "size_hint"
                    if values.len() == 1
                        && self.world.tys.kind(ret_ty) == K::Tuple
                        && self.world.tys.args_of(ret_ty).len() == 2
                        && let Some(opt_def) = self.world.prelude_def("Option", true)
                        && let Some(some_v) = self.adt_variant_by_name(opt_def, "Some") =>
                {
                    let iter_ptr = self.scalar(values[0].0, recv_ty)?;
                    let len = self.b.load(Type::I64, MemFlags::aligned(8), iter_ptr, il.length_off as i32);
                    let opt_ty = self.world.tys.arg(ret_ty, 1);
                    let some_len = self.construct(opt_ty, some_v, &[V::Scalar(len)])?;
                    return self.construct(ret_ty, NONE, &[V::Scalar(len), some_len]).map(Some);
                }
                _ => {}
            }
        }
        Ok(None)
    }
}
