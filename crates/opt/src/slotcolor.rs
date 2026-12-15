use crate::alias::{NO_OWNER, escapes_with_owners_nc_into};
use crate::cfg::{Cfg, for_each_successor, for_each_successor_block};
use nanorust_ir::{BinaryOp, Block, Body, CastOp, InstData, StackSlot, Type};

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

struct SlotColorScratch {
    slot_mixed_entry: Vec<bool>,
    owner: Vec<u32>,
    escaped: Vec<bool>,
    cands: Vec<usize>,
    cand_of: Vec<u16>,
    has_use: Vec<u64>,
    first_at: Vec<Vec<(usize, u16)>>,
    last_at: Vec<Vec<(usize, u16)>>,
    entry_first: Vec<u16>,
    seen_block_first: Vec<usize>,
    seen_block_last: Vec<usize>,
    touched: Vec<u16>,
    used_any: Vec<u64>,
    cap_mask: Vec<u64>,
    fwd_in: Vec<u64>,
    bwd_in: Vec<u64>,
    bwd_out: Vec<u64>,
    fwd_out: Vec<u64>,
    tmp: Vec<u64>,
    interfere: Vec<u64>,
    cur: Vec<u64>,
    order: Vec<usize>,
    groups_rep: Vec<usize>,
    groups_size: Vec<u32>,
    groups_align: Vec<u32>,
    groups_interfere: Vec<u64>,
    remap: Vec<Option<usize>>,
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
            first_at: Vec::new(),
            last_at: Vec::new(),
            entry_first: Vec::new(),
            seen_block_first: Vec::new(),
            seen_block_last: Vec::new(),
            touched: Vec::new(),
            used_any: Vec::new(),
            cap_mask: Vec::new(),
            fwd_in: Vec::new(),
            bwd_in: Vec::new(),
            bwd_out: Vec::new(),
            fwd_out: Vec::new(),
            tmp: Vec::new(),
            interfere: Vec::new(),
            cur: Vec::new(),
            order: Vec::new(),
            groups_rep: Vec::new(),
            groups_size: Vec::new(),
            groups_align: Vec::new(),
            groups_interfere: Vec::new(),
            remap: Vec::new(),
        }
    }
}

thread_local! {
    static SLOTCOLOR_SCRATCH: std::cell::RefCell<SlotColorScratch> = const { std::cell::RefCell::new(SlotColorScratch::new()) };
}

fn collect_uses_into(body: &Body, cfg: &Cfg, words: usize, sc: &mut SlotColorScratch) {
    let SlotColorScratch {
        slot_mixed_entry,
        owner,
        cand_of,
        has_use,
        first_at,
        last_at,
        entry_first,
        seen_block_first,
        seen_block_last,
        touched,
        ..
    } = sc;
    let n_blocks = body.blocks.len();
    has_use.clear();
    has_use.resize(n_blocks * words, 0);
    if first_at.len() < n_blocks {
        first_at.resize_with(n_blocks, Vec::new);
        last_at.resize_with(n_blocks, Vec::new);
    }
    for i in 0..n_blocks {
        first_at[i].clear();
        last_at[i].clear();
    }
    let entry_idx = body.entry().index();
    entry_first.clear();
    for (slot, &mixed) in slot_mixed_entry.iter().enumerate() {
        if mixed {
            let c = cand_of[slot];
            if c != u16::MAX {
                set_bit(&mut has_use[entry_idx * words..(entry_idx + 1) * words], usize::from(c));
                entry_first.push(c);
            }
        }
    }
    seen_block_first.clear();
    seen_block_first.resize(cand_of.len(), usize::MAX);
    seen_block_last.clear();
    seen_block_last.resize(cand_of.len(), usize::MAX);
    touched.clear();
    for &block in &cfg.rpo {
        let bi = block.index();
        touched.clear();
        if bi == entry_idx {
            for &c in entry_first.iter() {
                let ci = usize::from(c);
                if seen_block_first[ci] == usize::MAX {
                    seen_block_first[ci] = 0;
                    seen_block_last[ci] = 0;
                    touched.push(c);
                }
            }
        }
        let insts = &body.blocks[Block::new(bi)].insts;
        for (ii, &inst) in insts.iter().enumerate() {
            let data = body.insts[inst];
            if matches!(data, InstData::StackAddr { .. }) {
                continue;
            }
            let pure_ptr_op = match data {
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
            };
            if pure_ptr_op {
                continue;
            }
            let mut record = |v: nanorust_ir::Value| {
                let s = owner[v.index()];
                if s != NO_OWNER {
                    let c = cand_of[s as usize];
                    if c != u16::MAX {
                        let ci = usize::from(c);
                        if seen_block_first[ci] == usize::MAX {
                            seen_block_first[ci] = ii;
                            touched.push(c);
                        }
                        seen_block_last[ci] = ii;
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
        if !touched.is_empty() {
            let row = &mut has_use[bi * words..(bi + 1) * words];
            for &c in touched.iter() {
                let ci = usize::from(c);
                set_bit(row, ci);
                first_at[bi].push((seen_block_first[ci], c));
                last_at[bi].push((seen_block_last[ci], c));
                seen_block_first[ci] = usize::MAX;
                seen_block_last[ci] = usize::MAX;
            }
            first_at[bi].sort_unstable();
            last_at[bi].sort_unstable();
        }
    }
}

pub fn run(body: &mut Body, nocapture: &[u64]) -> bool {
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
        collect_uses_into(body, &cfg, words, &mut sc);
        let SlotColorScratch {
            escaped,
            cands,
            has_use,
            first_at,
            last_at,
            used_any,
            cap_mask,
            fwd_in,
            bwd_in,
            bwd_out,
            fwd_out,
            tmp,
            interfere,
            cur,
            order,
            groups_rep,
            groups_size,
            groups_align,
            groups_interfere,
            remap,
            ..
        } = &mut *sc;
        used_any.clear();
        used_any.resize(words, 0);
        let n_blocks = body.blocks.len();
        for &block in &cfg.rpo {
            let bi = block.index();
            or_assign(used_any, &has_use[bi * words..(bi + 1) * words]);
        }
        cap_mask.clear();
        cap_mask.resize(words, 0);
        let mut live_cands = 0usize;
        for (ci, &slot) in cands.iter().enumerate() {
            if get_bit(used_any, ci) {
                live_cands += 1;
                if escaped[slot] {
                    set_bit(cap_mask, ci);
                }
            }
        }
        if live_cands < 2 {
            return false;
        }
        fwd_in.clear();
        fwd_in.resize(n_blocks * words, 0);
        bwd_in.clear();
        bwd_in.resize(n_blocks * words, 0);
        bwd_out.clear();
        bwd_out.resize(n_blocks * words, 0);
        if cfg.rpo.len() > 1 {
            fwd_out.clear();
            fwd_out.resize(n_blocks * words, 0);
            tmp.clear();
            tmp.resize(words, 0);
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
                                tmp[w] |= bwd_in[sbase + w];
                            }
                        }
                    });
                    bwd_out[base..base + words].copy_from_slice(tmp);
                    for w in 0..words {
                        tmp[w] |= has_use[base + w];
                    }
                    if tmp[..] != bwd_in[base..base + words] {
                        bwd_in[base..base + words].copy_from_slice(tmp);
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
        for &block in &cfg.rpo {
            let bi = block.index();
            let base = bi * words;
            for w in 0..words {
                cur[w] = fwd_in[base + w] & (bwd_in[base + w] | cap_mask[w]);
            }
            add_clique(interfere, words, cur);
            if first_at[bi].is_empty() {
                continue;
            }
            let firsts = &first_at[bi];
            let lasts = &last_at[bi];
            let mut fi = 0usize;
            let mut li = 0usize;
            while fi < firsts.len() || li < lasts.len() {
                let next_f = firsts.get(fi).map_or(usize::MAX, |&(ii, _)| ii);
                let next_l = lasts.get(li).map_or(usize::MAX, |&(ii, _)| ii);
                let ii = next_f.min(next_l);
                while fi < firsts.len() && firsts[fi].0 == ii {
                    let ci = usize::from(firsts[fi].1);
                    set_bit(cur, ci);
                    connect_with_active(interfere, words, ci, cur);
                    fi += 1;
                }
                while li < lasts.len() && lasts[li].0 == ii {
                    let ci = usize::from(lasts[li].1);
                    if !get_bit(cap_mask, ci) && !get_bit(&bwd_out[base..base + words], ci) {
                        clear_bit(cur, ci);
                    }
                    li += 1;
                }
            }
        }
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
            for g in 0..groups_rep.len() {
                if !get_bit(&groups_interfere[g * words..(g + 1) * words], ci) {
                    chosen = Some(g);
                    break;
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
