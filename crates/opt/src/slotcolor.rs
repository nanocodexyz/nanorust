type BlockSlotEvents = Vec<Vec<(usize, u16)>>;

use crate::alias::{NO_OWNER, escapes_with_owners_nc};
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

fn collect_uses(
    body: &Body,
    cfg: &Cfg,
    owner: &[u32],
    cand_of: &[u16],
    slot_mixed_entry: &[bool],
    words: usize,
) -> (Vec<u64>, BlockSlotEvents, BlockSlotEvents) {
    let n_blocks = body.blocks.len();
    let mut has_use = vec![0u64; n_blocks * words];
    let mut first_at: Vec<Vec<(usize, u16)>> = vec![Vec::new(); n_blocks];
    let mut last_at: Vec<Vec<(usize, u16)>> = vec![Vec::new(); n_blocks];
    let entry_idx = body.entry().index();
    let mut entry_first: Vec<u16> = Vec::new();
    for (slot, &mixed) in slot_mixed_entry.iter().enumerate() {
        if mixed {
            let c = cand_of[slot];
            if c != u16::MAX {
                set_bit(&mut has_use[entry_idx * words..(entry_idx + 1) * words], usize::from(c));
                entry_first.push(c);
            }
        }
    }
    let mut seen_block_first = vec![usize::MAX; cand_of.len()];
    let mut seen_block_last = vec![usize::MAX; cand_of.len()];
    let mut touched: Vec<u16> = Vec::new();
    for &block in &cfg.rpo {
        let bi = block.index();
        touched.clear();
        if bi == entry_idx {
            for &c in &entry_first {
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
            for &c in &touched {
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
    (has_use, first_at, last_at)
}

pub fn run(body: &mut Body, nocapture: &[u64]) -> bool {
    let slot_count = body.slots.len();
    if slot_count < 2 {
        return false;
    }
    let cfg = crate::cfg::borrow_cfg(body);
    let mut slot_mixed_entry = vec![false; slot_count];
    let (owner, escaped) = escapes_with_owners_nc(
        body,
        &cfg,
        nocapture,
        &mut |slot, blk| {
            if blk == body.entry() {
                slot_mixed_entry[slot as usize] = true;
            }
        },
        &mut |_, _| {},
    );
    if owner.is_empty() {
        return false;
    }
    let mut cands: Vec<usize> = (0..slot_count).collect();
    if cands.len() > SLOT_COLOR_MAX {
        cands.sort_by(|&a, &b| {
            body.slots[StackSlot::new(b)]
                .size
                .cmp(&body.slots[StackSlot::new(a)].size)
                .then_with(|| body.slots[StackSlot::new(b)].align.cmp(&body.slots[StackSlot::new(a)].align))
                .then_with(|| a.cmp(&b))
        });
        cands.truncate(SLOT_COLOR_MAX);
        cands.sort_unstable();
    }
    let k = cands.len();
    let mut cand_of = vec![u16::MAX; slot_count];
    for (ci, &slot) in cands.iter().enumerate() {
        cand_of[slot] = ci as u16;
    }
    let words = k.div_ceil(64);
    let (has_use, first_at, last_at) = collect_uses(body, &cfg, &owner, &cand_of, &slot_mixed_entry, words);
    let mut used_any = vec![0u64; words];
    let n_blocks = body.blocks.len();
    for &block in &cfg.rpo {
        let bi = block.index();
        or_assign(&mut used_any, &has_use[bi * words..(bi + 1) * words]);
    }
    let mut cap_mask = vec![0u64; words];
    let mut live_cands = 0usize;
    for (ci, &slot) in cands.iter().enumerate() {
        if get_bit(&used_any, ci) {
            live_cands += 1;
            if escaped[slot] {
                set_bit(&mut cap_mask, ci);
            }
        }
    }
    if live_cands < 2 {
        return false;
    }
    let mut fwd_in = vec![0u64; n_blocks * words];
    let mut bwd_in = vec![0u64; n_blocks * words];
    let mut bwd_out = vec![0u64; n_blocks * words];
    if cfg.rpo.len() > 1 {
        let mut fwd_out = vec![0u64; n_blocks * words];
        let mut tmp = vec![0u64; words];
        loop {
            let mut dirty = false;
            for &block in &cfg.rpo {
                let bi = block.index();
                let base = bi * words;
                for w in 0..words {
                    tmp[w] = fwd_in[base + w] | has_use[base + w];
                }
                if tmp[..] != fwd_out[base..base + words] {
                    fwd_out[base..base + words].copy_from_slice(&tmp);
                    for_each_successor_block(body, block, |succ| {
                        let si = succ.index();
                        if cfg.order[si] != crate::cfg::NONE {
                            let sbase = si * words;
                            if or_assign(&mut fwd_in[sbase..sbase + words], &tmp) {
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
                    if cfg.order[si] != crate::cfg::NONE {
                        let sbase = si * words;
                        for w in 0..words {
                            tmp[w] |= bwd_in[sbase + w];
                        }
                    }
                });
                bwd_out[base..base + words].copy_from_slice(&tmp);
                for w in 0..words {
                    tmp[w] |= has_use[base + w];
                }
                if tmp[..] != bwd_in[base..base + words] {
                    bwd_in[base..base + words].copy_from_slice(&tmp);
                    dirty = true;
                }
            }
            if !dirty {
                break;
            }
        }
    }
    let mut interfere = vec![0u64; k * words];
    let mut cur = vec![0u64; words];
    for &block in &cfg.rpo {
        let bi = block.index();
        let base = bi * words;
        for w in 0..words {
            cur[w] = fwd_in[base + w] & (bwd_in[base + w] | cap_mask[w]);
        }
        add_clique(&mut interfere, words, &cur);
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
                set_bit(&mut cur, ci);
                connect_with_active(&mut interfere, words, ci, &cur);
                fi += 1;
            }
            while li < lasts.len() && lasts[li].0 == ii {
                let ci = usize::from(lasts[li].1);
                if !get_bit(&cap_mask, ci) && !get_bit(&bwd_out[base..base + words], ci) {
                    clear_bit(&mut cur, ci);
                }
                li += 1;
            }
        }
    }
    let mut order: Vec<usize> = (0..k).filter(|&ci| get_bit(&used_any, ci)).collect();
    order.sort_by(|&a, &b| {
        let sa = cands[a];
        let sb = cands[b];
        body.slots[StackSlot::new(sb)]
            .size
            .cmp(&body.slots[StackSlot::new(sa)].size)
            .then_with(|| body.slots[StackSlot::new(sb)].align.cmp(&body.slots[StackSlot::new(sa)].align))
            .then_with(|| sa.cmp(&sb))
    });
    let mut groups_rep: Vec<usize> = Vec::new();
    let mut groups_size: Vec<u32> = Vec::new();
    let mut groups_align: Vec<u32> = Vec::new();
    let mut groups_interfere: Vec<u64> = Vec::new();
    let mut remap: Vec<Option<usize>> = vec![None; slot_count];
    let mut merged_any = false;
    for &ci in &order {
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
}
