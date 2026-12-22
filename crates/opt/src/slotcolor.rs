use crate::alias::{NO_OWNER, Root, escapes_with_owners_nc_into, root_of};
use crate::cfg::{for_each_successor, for_each_successor_block};
use nanorust_ir::{BinaryOp, Block, Body, Callee, CastOp, InstData, Module, ParamKind, StackSlot, Type, Value, ValueDef};

const SLOT_COLOR_MAX: usize = 512;

fn set_bit(words: &mut [u64], bit: usize) {
    words[bit >> 6] |= 1u64 << (bit & 63);
}

fn clear_bit(words: &mut [u64], bit: usize) {
    words[bit >> 6] &= !(1u64 << (bit & 63));
}

fn get_bit(words: &[u64], bit: usize) -> bool {
    ((words[bit >> 6] >> (bit & 63)) & 1) != 0
}

fn or_assign(dst: &mut [u64], src: &[u64]) -> bool {
    let mut changed = false;
    for (d, &s) in dst.iter_mut().zip(src.iter()) {
        let next = *d | s;
        if next != *d {
            *d = next;
            changed = true;
        }
    }
    changed
}

fn connect_with_active(interfere: &mut [u64], words: usize, cand: usize, active: &[u64]) {
    let row = cand * words;
    for w in 0..words {
        let mut mask = active[w];
        interfere[row + w] |= mask;
        while mask != 0 {
            let b = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            let other = (w << 6) + b;
            interfere[other * words + (cand >> 6)] |= 1u64 << (cand & 63);
        }
    }
}

fn add_clique(interfere: &mut [u64], words: usize, active: &[u64]) {
    for w in 0..words {
        let mut mask = active[w];
        while mask != 0 {
            let b = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            let cand = (w << 6) + b;
            let row = cand * words;
            for j in 0..words {
                interfere[row + j] |= active[j];
            }
        }
    }
}

fn const_u64(body: &Body, val: Value) -> Option<u64> {
    let v = body.resolve(val);
    let ValueDef::Result(inst, 0) = body.values[v].def else {
        return None;
    };
    if let InstData::Iconst { imm, .. } = body.insts[inst] {
        u64::try_from(imm).ok()
    } else {
        None
    }
}

fn byte_mask_for(off: i64, len: u64, slot_size: u32) -> u64 {
    if off < 0 || slot_size == 0 || slot_size > 64 {
        return 0;
    }
    let start = off as u64;
    if start >= u64::from(slot_size) {
        return 0;
    }
    let end = start.saturating_add(len).min(u64::from(slot_size));
    let width = end - start;
    if width == 0 {
        return 0;
    }
    let bits = if width >= 64 { u64::MAX } else { (1u64 << width) - 1 };
    bits << start
}

fn full_mask_for(slot_size: u32) -> u64 {
    if slot_size == 0 || slot_size > 64 {
        0
    } else if slot_size == 64 {
        u64::MAX
    } else {
        (1u64 << slot_size) - 1
    }
}

#[derive(Clone, Copy)]
enum WriteEffect {
    None,
    FullKill(u16),
    PartialBytes(u16, u64),
}

fn classify_write_effect(
    module: &Module,
    body: &Body,
    inst_data: InstData,
    owner: &[u32],
    cand_of: &[u16],
    cap_mask: &[u64],
) -> WriteEffect {
    match inst_data {
        InstData::Store { flags, offset, args } if !flags.volatile => {
            let val = args[0];
            let addr = args[1];
            let s = owner[addr.index()];
            if s == NO_OWNER || owner[val.index()] == s {
                return WriteEffect::None;
            }
            let c = cand_of[s as usize];
            if c == u16::MAX || get_bit(cap_mask, usize::from(c)) {
                return WriteEffect::None;
            }
            let (Root::Slot(rs), off) = root_of(body, addr, i64::from(offset)) else {
                return WriteEffect::None;
            };
            if rs != s {
                return WriteEffect::None;
            }
            let sz = body.slots.raw[s as usize].size;
            let bytes = u64::from(body.value_type(val).bytes());
            if off == 0 && bytes >= u64::from(sz) {
                WriteEffect::FullKill(c)
            } else {
                let mask = byte_mask_for(off, bytes, sz);
                if mask != 0 {
                    WriteEffect::PartialBytes(c, mask)
                } else {
                    WriteEffect::None
                }
            }
        }
        InstData::Memset { args } => {
            let dst = args[0];
            let s = owner[dst.index()];
            if s == NO_OWNER {
                return WriteEffect::None;
            }
            let c = cand_of[s as usize];
            if c == u16::MAX || get_bit(cap_mask, usize::from(c)) {
                return WriteEffect::None;
            }
            let (Root::Slot(rs), off) = root_of(body, dst, 0) else {
                return WriteEffect::None;
            };
            let Some(len) = const_u64(body, args[2]) else {
                return WriteEffect::None;
            };
            if rs != s {
                return WriteEffect::None;
            }
            let sz = body.slots.raw[s as usize].size;
            if off == 0 && len >= u64::from(sz) {
                WriteEffect::FullKill(c)
            } else {
                let mask = byte_mask_for(off, len, sz);
                if mask != 0 {
                    WriteEffect::PartialBytes(c, mask)
                } else {
                    WriteEffect::None
                }
            }
        }
        InstData::Memcpy { args } | InstData::Memmove { args } => {
            let dst = args[0];
            let src = args[1];
            let s = owner[dst.index()];
            if s == NO_OWNER || owner[src.index()] == s {
                return WriteEffect::None;
            }
            let c = cand_of[s as usize];
            if c == u16::MAX || get_bit(cap_mask, usize::from(c)) {
                return WriteEffect::None;
            }
            let (Root::Slot(rs), off) = root_of(body, dst, 0) else {
                return WriteEffect::None;
            };
            let Some(len) = const_u64(body, args[2]) else {
                return WriteEffect::None;
            };
            if rs != s {
                return WriteEffect::None;
            }
            let sz = body.slots.raw[s as usize].size;
            if off == 0 && len >= u64::from(sz) {
                WriteEffect::FullKill(c)
            } else {
                let mask = byte_mask_for(off, len, sz);
                if mask != 0 {
                    WriteEffect::PartialBytes(c, mask)
                } else {
                    WriteEffect::None
                }
            }
        }
        InstData::Call {
            callee: Callee::Direct(fid),
            args,
        } => {
            let params = &module.func(fid).sig.params;
            let call_args = body.list(args);
            let mut sret_slot = None;
            for (i, p) in params.iter().enumerate() {
                if matches!(p.kind, ParamKind::Sret)
                    && let Some(&arg) = call_args.get(i)
                {
                    let s = owner[arg.index()];
                    if s != NO_OWNER {
                        let c = cand_of[s as usize];
                        if c != u16::MAX
                            && !get_bit(cap_mask, usize::from(c))
                            && matches!(root_of(body, arg, 0), (Root::Slot(rs), 0) if rs == s)
                        {
                            let alias_other = call_args.iter().enumerate().any(|(j, &a)| j != i && owner[a.index()] == s);
                            if !alias_other {
                                sret_slot = Some(c);
                            }
                        }
                    }
                    break;
                }
            }
            match sret_slot {
                Some(c) => WriteEffect::FullKill(c),
                None => WriteEffect::None,
            }
        }
        _ => WriteEffect::None,
    }
}

fn is_pure_ptr_op(body: &Body, inst: nanorust_ir::Inst, data: InstData, owner: &[u32]) -> bool {
    match data {
        InstData::StackAddr { .. } => true,
        InstData::Binary {
            op: BinaryOp::Iadd | BinaryOp::Isub,
            ..
        } => {
            let res = body.inst_results(inst)[0];
            owner[res.index()] != NO_OWNER
        }
        InstData::Cast {
            op: CastOp::Bitcast,
            to: Type::Ptr,
            arg,
        } if body.value_type(arg) == Type::Ptr => {
            let res = body.inst_results(inst)[0];
            owner[res.index()] != NO_OWNER
        }
        _ => false,
    }
}

struct SlotColorScratch {
    slot_mixed_entry: Vec<bool>,
    owner: Vec<u32>,
    escaped: Vec<bool>,
    cands: Vec<usize>,
    cand_of: Vec<u16>,
    has_use: Vec<u64>,
    ue_use: Vec<u64>,
    def_kill: Vec<u64>,
    killed_bytes: Vec<u64>,
    touched_bytes: Vec<u16>,
    used_any: Vec<u64>,
    cap_mask: Vec<u64>,
    first_touch: Vec<usize>,
    first_touched: Vec<u16>,
    fwd_in: Vec<u64>,
    fwd_out: Vec<u64>,
    live_in: Vec<u64>,
    live_out: Vec<u64>,
    tmp: Vec<u64>,
    interfere: Vec<u64>,
    cur: Vec<u64>,
    order: Vec<usize>,
    groups_rep: Vec<usize>,
    groups_size: Vec<u32>,
    groups_align: Vec<u32>,
    groups_interfere: Vec<u64>,
    remap: Vec<Option<usize>>,
    inst_touches: Vec<u16>,
}

impl SlotColorScratch {
    const fn new() -> Self {
        Self {
            slot_mixed_entry: Vec::new(),
            owner: Vec::new(),
            escaped: Vec::new(),
            cands: Vec::new(),
            cand_of: Vec::new(),
            has_use: Vec::new(),
            ue_use: Vec::new(),
            def_kill: Vec::new(),
            killed_bytes: Vec::new(),
            touched_bytes: Vec::new(),
            used_any: Vec::new(),
            cap_mask: Vec::new(),
            first_touch: Vec::new(),
            first_touched: Vec::new(),
            fwd_in: Vec::new(),
            fwd_out: Vec::new(),
            live_in: Vec::new(),
            live_out: Vec::new(),
            tmp: Vec::new(),
            interfere: Vec::new(),
            cur: Vec::new(),
            order: Vec::new(),
            groups_rep: Vec::new(),
            groups_size: Vec::new(),
            groups_align: Vec::new(),
            groups_interfere: Vec::new(),
            remap: Vec::new(),
            inst_touches: Vec::new(),
        }
    }
}

thread_local! {
    static SLOTCOLOR_SCRATCH: std::cell::RefCell<SlotColorScratch> = const { std::cell::RefCell::new(SlotColorScratch::new()) };
}

fn collect_inst_touches(body: &Body, inst: nanorust_ir::Inst, data: InstData, owner: &[u32], cand_of: &[u16], out: &mut Vec<u16>) {
    out.clear();
    let mut record = |v: Value| {
        let s = owner[v.index()];
        if s != NO_OWNER {
            let c = cand_of[s as usize];
            if c != u16::MAX && !out.contains(&c) {
                out.push(c);
            }
        }
    };
    body.for_each_arg(inst, &mut record);
    if data.is_terminator() {
        for_each_successor(body, inst, |call| {
            let target = body.block_call(call).block;
            let params = &body.blocks[target].params;
            for (&arg, &param) in body.block_call_args(call).iter().zip(params) {
                let s = owner[arg.index()];
                if s != NO_OWNER && owner[param.index()] != s {
                    record(arg);
                }
            }
        });
    }
}

pub fn run(module: &Module, body: &mut Body, nocapture: &[u64]) -> bool {
    let slot_count = body.slots.len();
    if slot_count < 2 {
        return false;
    }
    let cfg = crate::cfg::borrow_cfg(body);
    SLOTCOLOR_SCRATCH.with(|cell| {
        let mut sc = cell.borrow_mut();
        sc.slot_mixed_entry.clear();
        sc.slot_mixed_entry.resize(slot_count, false);
        let SlotColorScratch {
            slot_mixed_entry,
            owner,
            escaped,
            ..
        } = &mut *sc;
        escapes_with_owners_nc_into(
            body,
            &cfg,
            nocapture,
            &mut |slot, blk| {
                if blk == body.entry() {
                    slot_mixed_entry[slot as usize] = true;
                }
            },
            &mut |_, _| {},
            owner,
            escaped,
        );
        if sc.owner.is_empty() {
            return false;
        }
        sc.cands.clear();
        sc.cands.extend(0..slot_count);
        if sc.cands.len() > SLOT_COLOR_MAX {
            sc.cands.sort_by(|&a, &b| {
                body.slots[StackSlot::new(b)]
                    .size
                    .cmp(&body.slots[StackSlot::new(a)].size)
                    .then_with(|| body.slots[StackSlot::new(b)].align.cmp(&body.slots[StackSlot::new(a)].align))
                    .then_with(|| a.cmp(&b))
            });
            sc.cands.truncate(SLOT_COLOR_MAX);
            sc.cands.sort_unstable();
        }
        let k = sc.cands.len();
        sc.cand_of.clear();
        sc.cand_of.resize(slot_count, u16::MAX);
        {
            let SlotColorScratch { cands, cand_of, .. } = &mut *sc;
            for (ci, &slot) in cands.iter().enumerate() {
                cand_of[slot] = ci as u16;
            }
        }
        let words = k.div_ceil(64);
        let n_blocks = body.blocks.len();
        let entry_idx = body.entry().index();
        let SlotColorScratch {
            slot_mixed_entry,
            owner,
            escaped,
            cands,
            cand_of,
            has_use,
            ue_use,
            def_kill,
            killed_bytes,
            touched_bytes,
            used_any,
            cap_mask,
            first_touch,
            first_touched,
            fwd_in,
            fwd_out,
            live_in,
            live_out,
            tmp,
            interfere,
            cur,
            order,
            groups_rep,
            groups_size,
            groups_align,
            groups_interfere,
            remap,
            inst_touches,
        } = &mut *sc;
        cap_mask.clear();
        cap_mask.resize(words, 0);
        for (ci, &slot) in cands.iter().enumerate() {
            if escaped[slot] || slot_mixed_entry[slot] {
                set_bit(cap_mask, ci);
            }
        }
        has_use.clear();
        has_use.resize(n_blocks * words, 0);
        ue_use.clear();
        ue_use.resize(n_blocks * words, 0);
        def_kill.clear();
        def_kill.resize(n_blocks * words, 0);
        killed_bytes.clear();
        killed_bytes.resize(k, 0);
        touched_bytes.clear();
        used_any.clear();
        used_any.resize(words, 0);

        for (slot, &mixed) in slot_mixed_entry.iter().enumerate() {
            if mixed {
                let c = cand_of[slot];
                if c != u16::MAX {
                    let ci = usize::from(c);
                    set_bit(&mut has_use[entry_idx * words..(entry_idx + 1) * words], ci);
                    set_bit(&mut ue_use[entry_idx * words..(entry_idx + 1) * words], ci);
                    set_bit(used_any, ci);
                }
            }
        }

        for &block in &cfg.rpo {
            let bi = block.index();
            let base = bi * words;
            let insts = &body.blocks.raw[bi].insts;
            for &c in touched_bytes.iter() {
                killed_bytes[usize::from(c)] = 0;
            }
            touched_bytes.clear();
            for &inst in insts.iter().rev() {
                let data = body.insts[inst];
                if is_pure_ptr_op(body, inst, data, owner) {
                    continue;
                }
                let eff = classify_write_effect(module, body, data, owner, cand_of, cap_mask);
                collect_inst_touches(body, inst, data, owner, cand_of, inst_touches);
                let killed_cand = match eff {
                    WriteEffect::FullKill(c) => {
                        let ci = usize::from(c);
                        set_bit(&mut has_use[base..base + words], ci);
                        set_bit(used_any, ci);
                        set_bit(&mut def_kill[base..base + words], ci);
                        clear_bit(&mut ue_use[base..base + words], ci);
                        if killed_bytes[ci] != 0 {
                            killed_bytes[ci] = 0;
                        }
                        Some(c)
                    }
                    WriteEffect::PartialBytes(c, mask) => {
                        let ci = usize::from(c);
                        set_bit(&mut has_use[base..base + words], ci);
                        set_bit(used_any, ci);
                        let full = full_mask_for(body.slots.raw[cands[ci]].size);
                        if killed_bytes[ci] == 0 {
                            touched_bytes.push(c);
                        }
                        killed_bytes[ci] |= mask;
                        if full != 0 && (killed_bytes[ci] & full) == full {
                            set_bit(&mut def_kill[base..base + words], ci);
                            clear_bit(&mut ue_use[base..base + words], ci);
                            killed_bytes[ci] = 0;
                        } else {
                            set_bit(&mut ue_use[base..base + words], ci);
                        }
                        Some(c)
                    }
                    WriteEffect::None => None,
                };
                for &c in inst_touches.iter() {
                    if Some(c) == killed_cand {
                        continue;
                    }
                    let ci = usize::from(c);
                    set_bit(&mut has_use[base..base + words], ci);
                    set_bit(used_any, ci);
                    set_bit(&mut ue_use[base..base + words], ci);
                    if killed_bytes[ci] != 0 {
                        killed_bytes[ci] = 0;
                    }
                }
            }
        }
        for &c in touched_bytes.iter() {
            killed_bytes[usize::from(c)] = 0;
        }
        touched_bytes.clear();

        let mut live_cands = 0usize;
        for ci in 0..k {
            if get_bit(used_any, ci) {
                live_cands += 1;
            }
        }
        if live_cands < 2 {
            return false;
        }

        fwd_in.clear();
        fwd_in.resize(n_blocks * words, 0);
        fwd_out.clear();
        fwd_out.resize(n_blocks * words, 0);
        live_in.clear();
        live_in.resize(n_blocks * words, 0);
        live_out.clear();
        live_out.resize(n_blocks * words, 0);
        tmp.clear();
        tmp.resize(words, 0);

        if cfg.rpo.len() > 1 {
            loop {
                let mut dirty = false;
                for &block in &cfg.rpo {
                    let bi = block.index();
                    let base = bi * words;
                    for w in 0..words {
                        tmp[w] = fwd_in[base + w] | has_use[base + w];
                    }
                    if tmp[..] != fwd_out[base..base + words] {
                        fwd_out[base..base + words].copy_from_slice(tmp);
                        for_each_successor_block(body, block, |succ| {
                            let si = succ.index();
                            if cfg.order[Block::new(si)] != crate::cfg::NONE {
                                let sbase = si * words;
                                if or_assign(&mut fwd_in[sbase..sbase + words], tmp) {
                                    dirty = true;
                                }
                            }
                        });
                    }
                }
                if !dirty {
                    break;
                }
            }
            loop {
                let mut dirty = false;
                for &block in cfg.rpo.iter().rev() {
                    let bi = block.index();
                    let base = bi * words;
                    tmp.fill(0);
                    for_each_successor_block(body, block, |succ| {
                        let si = succ.index();
                        if cfg.order[Block::new(si)] != crate::cfg::NONE {
                            let sbase = si * words;
                            for w in 0..words {
                                tmp[w] |= live_in[sbase + w];
                            }
                        }
                    });
                    live_out[base..base + words].copy_from_slice(tmp);
                    for w in 0..words {
                        tmp[w] = ue_use[base + w] | (tmp[w] & !def_kill[base + w]);
                    }
                    if tmp[..] != live_in[base..base + words] {
                        live_in[base..base + words].copy_from_slice(tmp);
                        dirty = true;
                    }
                }
                if !dirty {
                    break;
                }
            }
        }

        interfere.clear();
        interfere.resize(k * words, 0);
        cur.clear();
        cur.resize(words, 0);
        first_touch.clear();
        first_touch.resize(k, usize::MAX);
        first_touched.clear();

        for &block in &cfg.rpo {
            let bi = block.index();
            let base = bi * words;
            let insts = &body.blocks.raw[bi].insts;
            for &c in first_touched.iter() {
                first_touch[usize::from(c)] = usize::MAX;
            }
            first_touched.clear();
            for (ii, &inst) in insts.iter().enumerate() {
                let data = body.insts[inst];
                if is_pure_ptr_op(body, inst, data, owner) {
                    continue;
                }
                collect_inst_touches(body, inst, data, owner, cand_of, inst_touches);
                for &c in inst_touches.iter() {
                    let ci = usize::from(c);
                    if first_touch[ci] == usize::MAX {
                        first_touch[ci] = ii;
                        first_touched.push(c);
                    }
                }
            }
            for w in 0..words {
                let reached_out = fwd_in[base + w] | has_use[base + w];
                cur[w] = reached_out & (live_out[base + w] | cap_mask[w]);
            }
            add_clique(interfere, words, cur);
            for &c in touched_bytes.iter() {
                killed_bytes[usize::from(c)] = 0;
            }
            touched_bytes.clear();
            for (ii, &inst) in insts.iter().enumerate().rev() {
                let data = body.insts[inst];
                if is_pure_ptr_op(body, inst, data, owner) {
                    continue;
                }
                let eff = classify_write_effect(module, body, data, owner, cand_of, cap_mask);
                collect_inst_touches(body, inst, data, owner, cand_of, inst_touches);
                let write_cand = match eff {
                    WriteEffect::FullKill(c) | WriteEffect::PartialBytes(c, _) => Some(c),
                    WriteEffect::None => None,
                };
                for &c in inst_touches.iter() {
                    set_bit(cur, usize::from(c));
                }
                if let Some(c) = write_cand {
                    set_bit(cur, usize::from(c));
                }
                for &c in inst_touches.iter() {
                    connect_with_active(interfere, words, usize::from(c), cur);
                }
                if let Some(c) = write_cand {
                    connect_with_active(interfere, words, usize::from(c), cur);
                }
                for &c in inst_touches.iter() {
                    if Some(c) == write_cand {
                        continue;
                    }
                    let ci = usize::from(c);
                    if killed_bytes[ci] != 0 {
                        killed_bytes[ci] = 0;
                    }
                    if first_touch[ci] == ii && !get_bit(&fwd_in[base..base + words], ci) {
                        clear_bit(cur, ci);
                    }
                }
                match eff {
                    WriteEffect::FullKill(c) => {
                        let ci = usize::from(c);
                        clear_bit(cur, ci);
                        killed_bytes[ci] = 0;
                    }
                    WriteEffect::PartialBytes(c, mask) => {
                        let ci = usize::from(c);
                        let full = full_mask_for(body.slots.raw[cands[ci]].size);
                        if killed_bytes[ci] == 0 {
                            touched_bytes.push(c);
                        }
                        killed_bytes[ci] |= mask;
                        if (full != 0 && (killed_bytes[ci] & full) == full)
                            || (first_touch[ci] == ii && !get_bit(&fwd_in[base..base + words], ci))
                        {
                            clear_bit(cur, ci);
                            killed_bytes[ci] = 0;
                        }
                    }
                    WriteEffect::None => {}
                }
            }
            if bi == entry_idx {
                for (slot, &mixed) in slot_mixed_entry.iter().enumerate() {
                    if mixed {
                        let c = cand_of[slot];
                        if c != u16::MAX {
                            let ci = usize::from(c);
                            set_bit(cur, ci);
                            connect_with_active(interfere, words, ci, cur);
                        }
                    }
                }
            }
        }
        for &c in touched_bytes.iter() {
            killed_bytes[usize::from(c)] = 0;
        }
        touched_bytes.clear();

        order.clear();
        for ci in 0..k {
            if get_bit(used_any, ci) {
                order.push(ci);
            }
        }
        order.sort_by(|&a, &b| {
            let sa = cands[a];
            let sb = cands[b];
            body.slots[StackSlot::new(sb)]
                .size
                .cmp(&body.slots[StackSlot::new(sa)].size)
                .then_with(|| body.slots[StackSlot::new(sb)].align.cmp(&body.slots[StackSlot::new(sa)].align))
                .then_with(|| sa.cmp(&sb))
        });
        groups_rep.clear();
        groups_size.clear();
        groups_align.clear();
        groups_interfere.clear();
        remap.clear();
        remap.resize(slot_count, None);
        let mut merged_any = false;
        for &ci in order.iter() {
            let slot = cands[ci];
            let size = body.slots[StackSlot::new(slot)].size;
            let align = body.slots[StackSlot::new(slot)].align;
            let mut chosen: Option<usize> = None;
            let mut chosen_waste = u32::MAX;
            for g in 0..groups_rep.len() {
                if !get_bit(&groups_interfere[g * words..(g + 1) * words], ci) {
                    let gsz = groups_size[g];
                    let waste = gsz.abs_diff(size);
                    if chosen.is_none() || waste < chosen_waste {
                        chosen = Some(g);
                        chosen_waste = waste;
                        if waste == 0 {
                            break;
                        }
                    }
                }
            }
            if let Some(g) = chosen {
                let rep = groups_rep[g];
                groups_size[g] = groups_size[g].max(size);
                groups_align[g] = groups_align[g].max(align);
                let gbase = g * words;
                let rbase = ci * words;
                for w in 0..words {
                    groups_interfere[gbase + w] |= interfere[rbase + w];
                }
                remap[slot] = Some(rep);
                merged_any = true;
            } else {
                let g = groups_rep.len();
                groups_rep.push(slot);
                groups_size.push(size);
                groups_align.push(align);
                groups_interfere.resize((g + 1) * words, 0);
                let gbase = g * words;
                let rbase = ci * words;
                groups_interfere[gbase..gbase + words].copy_from_slice(&interfere[rbase..rbase + words]);
            }
        }
        if !merged_any {
            return false;
        }
        for (g, &rep) in groups_rep.iter().enumerate() {
            body.slots[StackSlot::new(rep)].size = groups_size[g];
            body.slots[StackSlot::new(rep)].align = groups_align[g];
        }
        for &block in &body.layout {
            for &inst in &body.blocks[block].insts {
                if let InstData::StackAddr { slot, offset } = body.insts[inst]
                    && let Some(rep) = remap[slot.index()]
                {
                    body.insts[inst] = InstData::StackAddr {
                        slot: StackSlot(rep as u32),
                        offset,
                    };
                }
            }
        }
        true
    })
}
