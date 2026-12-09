use crate::alias::{Loc, Memory, NO_OWNER, Root, root_of};
use crate::util::iconst_of;
use nanorust_ir::{Body, Callee, InstData, Module};
use std::cell::RefCell;

struct DseScratch {
    read_mask: Vec<ByteMask>,
    tracked_idx: Vec<u32>,
    tracked_slots: Vec<usize>,
    use_mask: Vec<ByteMask>,
    kill: Vec<ByteMask>,
    live_in: Vec<ByteMask>,
    live_out: Vec<ByteMask>,
    dead_slots: Vec<ByteMask>,
    dead_locs: Vec<Loc>,
    keep: Vec<bool>,
}

impl DseScratch {
    const fn new() -> Self {
        Self {
            read_mask: Vec::new(),
            tracked_idx: Vec::new(),
            tracked_slots: Vec::new(),
            use_mask: Vec::new(),
            kill: Vec::new(),
            live_in: Vec::new(),
            live_out: Vec::new(),
            dead_slots: Vec::new(),
            dead_locs: Vec::new(),
            keep: Vec::new(),
        }
    }
}

thread_local! {
    static DSE_SCRATCH: RefCell<DseScratch> = const { RefCell::new(DseScratch::new()) };
}

const SLOT_BYTES_MAX: usize = 256;
const DEAD_LOCS_MAX: usize = 32;

#[derive(Clone, Copy, Default)]
struct ByteMask([u64; 4]);

impl ByteMask {
    const ZERO: Self = Self([0; 4]);
    const ALL: Self = Self([u64::MAX; 4]);

    fn range(start: usize, len: usize) -> Self {
        let mut words = [0u64; 4];
        let end = (start + len).min(SLOT_BYTES_MAX);
        let mut pos = start;
        while pos < end {
            let word = pos / 64;
            let bit = pos % 64;
            let take = (end - pos).min(64 - bit);
            let mask = if take == 64 { u64::MAX } else { (1u64 << take) - 1 };
            words[word] |= mask << bit;
            pos += take;
        }
        Self(words)
    }

    fn is_subset_of(self, sup: Self) -> bool {
        (self.0[0] & !sup.0[0]) == 0 && (self.0[1] & !sup.0[1]) == 0 && (self.0[2] & !sup.0[2]) == 0 && (self.0[3] & !sup.0[3]) == 0
    }

    fn disjoint(self, other: Self) -> bool {
        (self.0[0] & other.0[0]) == 0 && (self.0[1] & other.0[1]) == 0 && (self.0[2] & other.0[2]) == 0 && (self.0[3] & other.0[3]) == 0
    }

    fn union_assign(&mut self, other: Self) {
        for i in 0..4 {
            self.0[i] |= other.0[i];
        }
    }

    fn clear_assign(&mut self, other: Self) {
        for i in 0..4 {
            self.0[i] &= !other.0[i];
        }
    }

    fn invert(self) -> Self {
        Self([!self.0[0], !self.0[1], !self.0[2], !self.0[3]])
    }

    fn eq_mask(self, other: Self) -> bool {
        self.0 == other.0
    }
}

fn slot_range(body: &Body, slot: u32, off: i64, size: usize) -> Option<ByteMask> {
    let slot_size = body.slots.get(slot as usize)?.size as usize;
    if slot_size > SLOT_BYTES_MAX || off < 0 {
        return None;
    }
    let start = usize::try_from(off).ok()?;
    if start.checked_add(size)? > slot_size {
        return None;
    }
    Some(ByteMask::range(start, size))
}

pub fn run(module: &Module, body: &mut Body, noalias: &[Option<u32>], nounwind: &[bool]) -> bool {
    if crate::inline::is_stub(body) {
        return false;
    }
    let mut has_store = false;
    for &block in &body.layout {
        for &inst in &body.blocks[block.index()].insts {
            if matches!(body.insts[inst.index()], InstData::Store { .. } | InstData::Memset { .. }) {
                has_store = true;
                break;
            }
        }
        if has_store {
            break;
        }
    }
    if !has_store {
        return false;
    }
    let cfg = crate::cfg::borrow_cfg(body);
    let memory = Memory::new(module, body, &cfg, noalias);
    let slot_count = body.slots.len();
    DSE_SCRATCH.with(|cell| {
        let mut sc = cell.borrow_mut();
        let DseScratch {
            read_mask,
            tracked_idx,
            tracked_slots,
            use_mask,
            kill,
            live_in,
            live_out,
            dead_slots,
            dead_locs,
            keep,
        } = &mut *sc;
        read_mask.clear();
        read_mask.resize(slot_count, ByteMask::ZERO);
        let mut has_trackable_slot = false;
        for s in 0..slot_count {
            if !memory.escaped[s] && (body.slots[s].size as usize) <= SLOT_BYTES_MAX {
                has_trackable_slot = true;
                break;
            }
        }
        if has_trackable_slot {
            for &block in &cfg.rpo {
                for &inst in &body.blocks[block.index()].insts {
                    match body.insts[inst.index()] {
                        InstData::Load { ty, flags, offset, addr } => {
                            let (root, off) = root_of(body, addr, i64::from(offset));
                            match root {
                                Root::Slot(s) if !memory.escaped[s as usize] => {
                                    if !flags.volatile
                                        && let Some(m) = slot_range(body, s, off, ty.bytes() as usize)
                                    {
                                        read_mask[s as usize].union_assign(m);
                                    } else {
                                        read_mask[s as usize] = ByteMask::ALL;
                                    }
                                }
                                Root::Value(_) => {
                                    let s = memory.slot_of_value(addr);
                                    if s != NO_OWNER && !memory.escaped[s as usize] {
                                        read_mask[s as usize] = ByteMask::ALL;
                                    }
                                }
                                _ => {}
                            }
                        }
                        InstData::Memcpy { args } | InstData::Memmove { args } => {
                            let (root, off) = root_of(body, args[1], 0);
                            match root {
                                Root::Slot(s) if !memory.escaped[s as usize] => {
                                    if let Some(len) = iconst_of(body, args[2]).and_then(|l| usize::try_from(l).ok())
                                        && let Some(m) = slot_range(body, s, off, len)
                                    {
                                        read_mask[s as usize].union_assign(m);
                                    } else {
                                        read_mask[s as usize] = ByteMask::ALL;
                                    }
                                }
                                Root::Value(_) => {
                                    let s = memory.slot_of_value(args[1]);
                                    if s != NO_OWNER && !memory.escaped[s as usize] {
                                        read_mask[s as usize] = ByteMask::ALL;
                                    }
                                }
                                _ => {}
                            }
                        }
                        InstData::AtomicLoad { addr, .. }
                        | InstData::AtomicRmw { args: [addr, _], .. }
                        | InstData::AtomicCas { args: [addr, _, _], .. } => {
                            let s = memory.slot_of_value(addr);
                            if s != NO_OWNER {
                                read_mask[s as usize] = ByteMask::ALL;
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        tracked_idx.clear();
        tracked_idx.resize(slot_count, u32::MAX);
        tracked_slots.clear();
        if has_trackable_slot {
            for s in 0..slot_count {
                if !memory.escaped[s]
                    && (body.slots[s].size as usize) <= SLOT_BYTES_MAX
                    && !read_mask[s].disjoint(ByteMask::ALL)
                    && tracked_slots.len() < 64
                {
                    tracked_idx[s] = tracked_slots.len() as u32;
                    tracked_slots.push(s);
                }
            }
        }
        let n_tracked = tracked_slots.len();
        let n_blocks = body.blocks.len();
        live_out.clear();
        if n_tracked > 0 && cfg.rpo.len() > 1 {
            let grid = n_blocks * n_tracked;
            use_mask.clear();
            use_mask.resize(grid, ByteMask::ZERO);
            kill.clear();
            kill.resize(grid, ByteMask::ZERO);
            for &block in &cfg.rpo {
                let base_i = block.index() * n_tracked;
                let insts = &body.blocks[block.index()].insts;
                if insts.len() < 2 {
                    continue;
                }
                for &inst in insts[..insts.len() - 1].iter().rev() {
                    match body.insts[inst.index()] {
                        InstData::Store { flags, offset, args } if !flags.volatile => {
                            let size = body.value_type(args[0]).bytes();
                            let (root, off) = root_of(body, args[1], i64::from(offset));
                            if let Root::Slot(s) = root {
                                let ti = tracked_idx[s as usize];
                                if ti != u32::MAX
                                    && let Some(m) = slot_range(body, s, off, size as usize)
                                {
                                    let idx = base_i + ti as usize;
                                    kill[idx].union_assign(m);
                                    use_mask[idx].clear_assign(m);
                                }
                            }
                        }
                        InstData::Memset { args } => {
                            let len_opt = iconst_of(body, args[2]).and_then(|l| usize::try_from(l).ok());
                            let (root, off) = root_of(body, args[0], 0);
                            if let Root::Slot(s) = root {
                                let ti = tracked_idx[s as usize];
                                if ti != u32::MAX
                                    && let Some(len) = len_opt
                                    && let Some(m) = slot_range(body, s, off, len)
                                {
                                    let idx = base_i + ti as usize;
                                    kill[idx].union_assign(m);
                                    use_mask[idx].clear_assign(m);
                                }
                            }
                        }
                        InstData::Memcpy { args } | InstData::Memmove { args } => {
                            let len_opt = iconst_of(body, args[2]).and_then(|l| usize::try_from(l).ok());
                            let (dst_root, dst_off) = root_of(body, args[0], 0);
                            if let Root::Slot(s) = dst_root {
                                let ti = tracked_idx[s as usize];
                                if ti != u32::MAX
                                    && let Some(len) = len_opt
                                    && let Some(m) = slot_range(body, s, dst_off, len)
                                {
                                    let idx = base_i + ti as usize;
                                    kill[idx].union_assign(m);
                                    use_mask[idx].clear_assign(m);
                                }
                            }
                            let (src_root, src_off) = root_of(body, args[1], 0);
                            match src_root {
                                Root::Slot(s) => {
                                    let ti = tracked_idx[s as usize];
                                    if ti != u32::MAX {
                                        let idx = base_i + ti as usize;
                                        if let Some(len) = len_opt
                                            && let Some(m) = slot_range(body, s, src_off, len)
                                        {
                                            use_mask[idx].union_assign(m);
                                        } else {
                                            use_mask[idx] = ByteMask::ALL;
                                        }
                                    }
                                }
                                Root::Value(_) => {
                                    let s = memory.slot_of_value(args[1]);
                                    if s != NO_OWNER {
                                        let ti = tracked_idx[s as usize];
                                        if ti != u32::MAX {
                                            use_mask[base_i + ti as usize] = ByteMask::ALL;
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                        InstData::Load { ty, flags, offset, addr } => {
                            let size = ty.bytes();
                            let (root, off) = root_of(body, addr, i64::from(offset));
                            match root {
                                Root::Slot(s) => {
                                    let ti = tracked_idx[s as usize];
                                    if ti != u32::MAX {
                                        let idx = base_i + ti as usize;
                                        if !flags.volatile
                                            && let Some(m) = slot_range(body, s, off, size as usize)
                                        {
                                            use_mask[idx].union_assign(m);
                                        } else {
                                            use_mask[idx] = ByteMask::ALL;
                                        }
                                    }
                                }
                                Root::Value(_) => {
                                    let s = memory.slot_of_value(addr);
                                    if s != NO_OWNER {
                                        let ti = tracked_idx[s as usize];
                                        if ti != u32::MAX {
                                            use_mask[base_i + ti as usize] = ByteMask::ALL;
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                        InstData::AtomicLoad { addr, .. }
                        | InstData::AtomicStore { args: [_, addr], .. }
                        | InstData::AtomicRmw { args: [addr, _], .. }
                        | InstData::AtomicCas { args: [addr, _, _], .. } => {
                            let s = memory.slot_of_value(addr);
                            if s != NO_OWNER {
                                let ti = tracked_idx[s as usize];
                                if ti != u32::MAX {
                                    use_mask[base_i + ti as usize] = ByteMask::ALL;
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            live_in.clear();
            live_in.resize(grid, ByteMask::ZERO);
            live_out.resize(grid, ByteMask::ZERO);
            loop {
                let mut dirty = false;
                for &block in cfg.rpo.iter().rev() {
                    let b_idx = block.index();
                    let base_i = b_idx * n_tracked;
                    let Some(term) = body.terminator(block) else {
                        continue;
                    };
                    for ti in 0..n_tracked {
                        let mut out_m = ByteMask::ZERO;
                        crate::cfg::for_each_successor(body, term, |call| {
                            let succ = body.block_call(call).block.index();
                            out_m.union_assign(live_in[succ * n_tracked + ti]);
                        });
                        live_out[base_i + ti] = out_m;
                        let mut in_m = out_m;
                        in_m.clear_assign(kill[base_i + ti]);
                        in_m.union_assign(use_mask[base_i + ti]);
                        if !in_m.eq_mask(live_in[base_i + ti]) {
                            live_in[base_i + ti] = in_m;
                            dirty = true;
                        }
                    }
                }
                if !dirty {
                    break;
                }
            }
        }
        let mut changed = false;
        dead_slots.clear();
        dead_slots.resize(slot_count, ByteMask::ZERO);
        dead_locs.clear();
        keep.clear();
        for &block in &cfg.rpo {
            let insts = &body.blocks[block.index()].insts;
            if insts.len() < 2 {
                continue;
            }
            let term = body.insts[insts[insts.len() - 1].index()];
            let exits_func = matches!(term, InstData::Return { .. } | InstData::Trap | InstData::Unreachable);
            if has_trackable_slot {
                if !live_out.is_empty() {
                    let base_i = block.index() * n_tracked;
                    for s in 0..slot_count {
                        let ti = tracked_idx[s];
                        dead_slots[s] = if ti != u32::MAX {
                            live_out[base_i + ti as usize].invert()
                        } else if exits_func && !memory.escaped[s] && (body.slots[s].size as usize) <= SLOT_BYTES_MAX {
                            ByteMask::ALL
                        } else {
                            ByteMask::ZERO
                        };
                    }
                } else if exits_func {
                    for s in 0..slot_count {
                        dead_slots[s] = if !memory.escaped[s] && (body.slots[s].size as usize) <= SLOT_BYTES_MAX {
                            ByteMask::ALL
                        } else {
                            ByteMask::ZERO
                        };
                    }
                } else {
                    dead_slots.fill(ByteMask::ZERO);
                }
            }
            dead_locs.clear();
            keep.clear();
            keep.resize(insts.len(), true);
            let mut block_changed = false;
            for idx in (0..insts.len() - 1).rev() {
                let inst = insts[idx];
                let data = body.insts[inst.index()];
                match data {
                    InstData::Store { flags, offset, args } if !flags.volatile => {
                        let size = body.value_type(args[0]).bytes();
                        let (root, off) = root_of(body, args[1], i64::from(offset));
                        if let Root::Slot(s) = root
                            && !memory.escaped[s as usize]
                            && let Some(m) = slot_range(body, s, off, size as usize)
                        {
                            if m.disjoint(read_mask[s as usize]) || m.is_subset_of(dead_slots[s as usize]) {
                                keep[idx] = false;
                                block_changed = true;
                                continue;
                            }
                            dead_slots[s as usize].union_assign(m);
                            continue;
                        }
                        let loc = Loc { root, offset: off, size };
                        let covered = dead_locs.iter().any(|entry| {
                            entry.root == loc.root
                                && entry.offset <= loc.offset
                                && loc.offset + i64::from(loc.size) <= entry.offset + i64::from(entry.size)
                        });
                        if covered {
                            keep[idx] = false;
                            block_changed = true;
                            continue;
                        }
                        if dead_locs.len() < DEAD_LOCS_MAX {
                            dead_locs.push(loc);
                        }
                    }
                    InstData::Store { flags, offset, args } if flags.volatile => {
                        let (root, _) = root_of(body, args[1], i64::from(offset));
                        if let Root::Slot(s) = root {
                            dead_slots[s as usize] = ByteMask::ZERO;
                        }
                        dead_locs.clear();
                    }
                    InstData::Memset { args } => {
                        let len_opt = iconst_of(body, args[2]).and_then(|l| usize::try_from(l).ok());
                        let (root, off) = root_of(body, args[0], 0);
                        if let Root::Slot(s) = root
                            && !memory.escaped[s as usize]
                            && let Some(len) = len_opt
                            && let Some(m) = slot_range(body, s, off, len)
                        {
                            if m.disjoint(read_mask[s as usize]) || m.is_subset_of(dead_slots[s as usize]) {
                                keep[idx] = false;
                                block_changed = true;
                                continue;
                            }
                            dead_slots[s as usize].union_assign(m);
                            continue;
                        }
                        if let Some(len) = len_opt
                            && let Ok(sz) = u32::try_from(len)
                            && dead_locs.len() < DEAD_LOCS_MAX
                        {
                            dead_locs.push(Loc {
                                root,
                                offset: off,
                                size: sz,
                            });
                        }
                    }
                    InstData::Memcpy { args } | InstData::Memmove { args } => {
                        let len_opt = iconst_of(body, args[2]).and_then(|l| usize::try_from(l).ok());
                        let (dst_root, dst_off) = root_of(body, args[0], 0);
                        let (src_root, src_off) = root_of(body, args[1], 0);
                        if let Root::Slot(s) = dst_root
                            && !memory.escaped[s as usize]
                            && let Some(len) = len_opt
                            && let Some(m) = slot_range(body, s, dst_off, len)
                        {
                            let src_safe = match src_root {
                                Root::Slot(ss) => slot_range(body, ss, src_off, len).is_some(),
                                _ => false,
                            };
                            if src_safe && (m.disjoint(read_mask[s as usize]) || m.is_subset_of(dead_slots[s as usize])) {
                                keep[idx] = false;
                                block_changed = true;
                                continue;
                            }
                            dead_slots[s as usize].union_assign(m);
                        } else if let Some(len) = len_opt
                            && let Ok(sz) = u32::try_from(len)
                            && dead_locs.len() < DEAD_LOCS_MAX
                        {
                            dead_locs.push(Loc {
                                root: dst_root,
                                offset: dst_off,
                                size: sz,
                            });
                        }
                        match src_root {
                            Root::Slot(s) if !memory.escaped[s as usize] => {
                                if let Some(len) = len_opt
                                    && let Some(m) = slot_range(body, s, src_off, len)
                                {
                                    dead_slots[s as usize].clear_assign(m);
                                } else {
                                    dead_slots[s as usize] = ByteMask::ZERO;
                                }
                            }
                            Root::Value(_) => {
                                let s = memory.slot_of_value(args[1]);
                                if s != NO_OWNER && !memory.escaped[s as usize] {
                                    dead_slots[s as usize] = ByteMask::ZERO;
                                }
                            }
                            _ => {}
                        }
                        if let Some(len) = len_opt
                            && let Ok(sz) = u32::try_from(len)
                        {
                            let src_loc = Loc {
                                root: src_root,
                                offset: src_off,
                                size: sz,
                            };
                            dead_locs.retain(|entry| !memory.may_alias(*entry, src_loc));
                        } else {
                            dead_locs.clear();
                        }
                    }
                    InstData::Load { ty, flags, offset, addr } => {
                        let size = ty.bytes();
                        let (root, off) = root_of(body, addr, i64::from(offset));
                        match root {
                            Root::Slot(s) if !memory.escaped[s as usize] => {
                                if !flags.volatile
                                    && let Some(m) = slot_range(body, s, off, size as usize)
                                {
                                    dead_slots[s as usize].clear_assign(m);
                                } else {
                                    dead_slots[s as usize] = ByteMask::ZERO;
                                }
                            }
                            Root::Value(_) => {
                                let s = memory.slot_of_value(addr);
                                if s != NO_OWNER && !memory.escaped[s as usize] {
                                    dead_slots[s as usize] = ByteMask::ZERO;
                                }
                            }
                            _ => {}
                        }
                        if flags.volatile {
                            dead_locs.clear();
                        } else {
                            let loc = Loc { root, offset: off, size };
                            dead_locs.retain(|entry| !memory.may_alias(*entry, loc));
                        }
                    }
                    InstData::Call { callee, .. } => {
                        let may_unwind = !matches!(
                            callee,
                            Callee::Direct(func) if nounwind.get(func.index()).copied().unwrap_or(false)
                        );
                        dead_locs.retain(|entry| !memory.call_observes(*entry, may_unwind));
                    }
                    InstData::AtomicLoad { addr, .. }
                    | InstData::AtomicStore { args: [_, addr], .. }
                    | InstData::AtomicRmw { args: [addr, _], .. }
                    | InstData::AtomicCas { args: [addr, _, _], .. } => {
                        dead_locs.clear();
                        if has_trackable_slot {
                            let s = memory.slot_of_value(addr);
                            if s != NO_OWNER {
                                dead_slots[s as usize] = ByteMask::ZERO;
                            }
                        }
                    }
                    InstData::Fence { .. } => {
                        dead_locs.clear();
                    }
                    InstData::Arm { .. } | InstData::X86 { .. } => {}
                    InstData::Invoke { .. } => {
                        dead_locs.clear();
                        if has_trackable_slot {
                            dead_slots.fill(ByteMask::ZERO);
                        }
                    }
                    _ => {}
                }
            }
            if block_changed {
                let mut i = 0usize;
                body.blocks[block.index()].insts.retain(|_| {
                    let k = keep[i];
                    i += 1;
                    k
                });
                changed = true;
            }
        }
        changed
    })
}
