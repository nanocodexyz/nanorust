use crate::alias::{Loc, Memory, NO_OWNER, Root, borrow_memory, call_may_unwind, root_of};
use crate::util::iconst_of;
use nanorust_ir::{Body, DataId, InstData, Module, StackSlot};
use std::cell::RefCell;

struct DseScratch {
    read_mask: Vec<ByteMask>,
    ever_read: Vec<bool>,
    ever_stored: Vec<bool>,
    large_idx: Vec<u8>,
    large_use: Vec<u64>,
    large_live_in: Vec<u64>,
    large_live_out: Vec<u64>,
    tracked_idx: Vec<u32>,
    tracked_slots: Vec<usize>,
    use_mask: Vec<ByteMask>,
    kill: Vec<ByteMask>,
    live_in: Vec<ByteMask>,
    live_out: Vec<ByteMask>,
    dead_slots: Vec<ByteMask>,
    dead_locs: Vec<Loc>,
    read_locs: Vec<Loc>,
    keep: Vec<bool>,
}

impl DseScratch {
    const fn new() -> Self {
        Self {
            read_mask: Vec::new(),
            ever_read: Vec::new(),
            ever_stored: Vec::new(),
            large_idx: Vec::new(),
            large_use: Vec::new(),
            large_live_in: Vec::new(),
            large_live_out: Vec::new(),
            tracked_idx: Vec::new(),
            tracked_slots: Vec::new(),
            use_mask: Vec::new(),
            kill: Vec::new(),
            live_in: Vec::new(),
            live_out: Vec::new(),
            dead_slots: Vec::new(),
            dead_locs: Vec::new(),
            read_locs: Vec::new(),
            keep: Vec::new(),
        }
    }
}

thread_local! {
    static DSE_SCRATCH: RefCell<DseScratch> = const { RefCell::new(DseScratch::new()) };
}

const SLOT_BYTES_MAX: usize = 256;
const DEAD_LOCS_MAX: usize = 48;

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
    let slot_size = body.slots.get(StackSlot::new(slot as usize))?.size as usize;
    if slot_size > SLOT_BYTES_MAX || off < 0 {
        return None;
    }
    let start = usize::try_from(off).ok()?;
    if start.checked_add(size)? > slot_size {
        return None;
    }
    Some(ByteMask::range(start, size))
}

fn slot_in_bounds(body: &Body, slot: u32, off: i64, size: u64) -> bool {
    let Some(info) = body.slots.get(StackSlot::new(slot as usize)) else {
        return false;
    };
    if off < 0 {
        return false;
    }
    let Ok(start) = u64::try_from(off) else {
        return false;
    };
    start.checked_add(size).is_some_and(|end| end <= u64::from(info.size))
}

fn data_in_bounds(module: &Module, data: u32, off: i64, size: u64) -> bool {
    if off < 0 {
        return false;
    }
    let resolved = module.resolve_data_alias(DataId::new(data as usize));
    let Some(init) = module.datas.get(resolved).and_then(|d| d.init.as_ref()) else {
        return false;
    };
    let Ok(start) = u64::try_from(off) else {
        return false;
    };
    start.checked_add(size).is_some_and(|end| end <= init.size())
}

fn covered_by_locs(locs: &[Loc], root: Root, offset: i64, size: u32) -> bool {
    if size == 0 {
        return true;
    }
    let start = i128::from(offset);
    let end = start + i128::from(size);
    let mut intervals = [(0i128, 0i128); DEAD_LOCS_MAX];
    let mut count = 0usize;
    for entry in locs {
        if entry.root != root || entry.size == 0 {
            continue;
        }
        let s = i128::from(entry.offset);
        let e = s + i128::from(entry.size);
        if s <= start && end <= e {
            return true;
        }
        if e > start && s < end && count < DEAD_LOCS_MAX {
            intervals[count] = (s.max(start), e.min(end));
            count += 1;
        }
    }
    if count < 2 {
        return false;
    }
    let slice = &mut intervals[..count];
    slice.sort_unstable_by_key(|&(s, _)| s);
    let mut covered = start;
    for &(s, e) in slice.iter() {
        if s > covered {
            return false;
        }
        if e > covered {
            covered = e;
            if covered >= end {
                return true;
            }
        }
    }
    covered >= end
}

fn is_redundant_self_store(
    body: &Body,
    memory: &Memory,
    insts: &[nanorust_ir::Inst],
    store_idx: usize,
    val: nanorust_ir::Value,
    loc: Loc,
) -> bool {
    let resolved = body.resolve(val);
    let nanorust_ir::ValueDef::Result(load_inst, 0) = body.values[resolved].def else {
        return false;
    };
    let InstData::Load {
        ty,
        flags: lflags,
        offset: loff,
        addr: laddr,
    } = body.insts[load_inst]
    else {
        return false;
    };
    if lflags.volatile || ty.bytes() != loc.size {
        return false;
    }
    let (lroot, loff_total) = root_of(body, laddr, i64::from(loff));
    if lroot != loc.root || loff_total != loc.offset {
        return false;
    }
    let start = store_idx.saturating_sub(32);
    for j in (start..store_idx).rev() {
        let cur = insts[j];
        if cur == load_inst {
            return true;
        }
        match body.insts[cur] {
            InstData::Store { flags, offset, args } => {
                if flags.volatile {
                    return false;
                }
                let (wroot, woff) = root_of(body, args[1], i64::from(offset));
                let wloc = Loc {
                    root: wroot,
                    offset: woff,
                    size: body.value_type(args[0]).bytes(),
                };
                if memory.may_alias(wloc, loc) {
                    return false;
                }
            }
            InstData::Memset { .. }
            | InstData::Memcpy { .. }
            | InstData::Memmove { .. }
            | InstData::Call { .. }
            | InstData::Invoke { .. }
            | InstData::TailCall { .. }
            | InstData::AtomicRmw { .. }
            | InstData::AtomicCas { .. }
            | InstData::Fence { .. } => return false,
            _ => {}
        }
    }
    false
}

pub fn run_with_nocapture(module: &Module, body: &mut Body, noalias: &[Option<u32>], nounwind: &[bool], nocapture: &[u64]) -> bool {
    if crate::inline::is_stub(body) {
        return false;
    }
    let has_slots = !body.slots.is_empty();
    let mut candidate = false;
    for &block in &body.layout {
        let mut writes_in_block = 0u32;
        let mut has_load_in_block = false;
        for &inst in &body.blocks[block].insts {
            match body.insts[inst] {
                InstData::Store { .. } => {
                    writes_in_block += 1;
                    if has_slots || writes_in_block >= 2 || has_load_in_block {
                        candidate = true;
                        break;
                    }
                }
                InstData::Memset { .. } | InstData::Memcpy { .. } | InstData::Memmove { .. } => {
                    candidate = true;
                    break;
                }
                InstData::Load { .. } => {
                    has_load_in_block = true;
                }
                _ => {}
            }
        }
        if candidate {
            break;
        }
    }
    if !candidate {
        return false;
    }
    let cfg = crate::cfg::borrow_cfg(body);
    let memory = borrow_memory(module, body, &cfg, noalias, nocapture);
    let slot_count = body.slots.len();
    DSE_SCRATCH.with(|cell| {
        let mut sc = cell.borrow_mut();
        let DseScratch {
            read_mask,
            ever_read,
            ever_stored,
            large_idx,
            large_use,
            large_live_in,
            large_live_out,
            tracked_idx,
            tracked_slots,
            use_mask,
            kill,
            live_in,
            live_out,
            dead_slots,
            dead_locs,
            read_locs,
            keep,
        } = &mut *sc;
        read_mask.clear();
        read_mask.resize(slot_count, ByteMask::ZERO);
        ever_read.clear();
        ever_read.resize(slot_count, false);
        ever_stored.clear();
        ever_stored.resize(slot_count, false);
        let mut has_trackable_slot = false;
        let mut has_unescaped_slot = false;
        for s in 0..slot_count {
            if !memory.escaped[s] {
                has_unescaped_slot = true;
                if (body.slots[StackSlot::new(s)].size as usize) <= SLOT_BYTES_MAX {
                    has_trackable_slot = true;
                }
            }
        }
        if has_unescaped_slot {
            for &block in &cfg.rpo {
                for &inst in &body.blocks[block].insts {
                    match body.insts[inst] {
                        InstData::Load { ty, flags, offset, addr } => {
                            let (root, off) = root_of(body, addr, i64::from(offset));
                            match root {
                                Root::Slot(s) if !memory.escaped[s as usize] => {
                                    ever_read[s as usize] = true;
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
                                        ever_read[s as usize] = true;
                                        read_mask[s as usize] = ByteMask::ALL;
                                    }
                                }
                                _ => {}
                            }
                        }
                        InstData::Memcpy { args } | InstData::Memmove { args } => {
                            if let Root::Slot(s) = root_of(body, args[0], 0).0
                                && !memory.escaped[s as usize]
                            {
                                ever_stored[s as usize] = true;
                            }
                            let (root, off) = root_of(body, args[1], 0);
                            match root {
                                Root::Slot(s) if !memory.escaped[s as usize] => {
                                    ever_read[s as usize] = true;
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
                                        ever_read[s as usize] = true;
                                        read_mask[s as usize] = ByteMask::ALL;
                                    }
                                }
                                _ => {}
                            }
                        }
                        InstData::Memset { args } => {
                            if let Root::Slot(s) = root_of(body, args[0], 0).0
                                && !memory.escaped[s as usize]
                            {
                                ever_stored[s as usize] = true;
                            }
                        }
                        InstData::AtomicLoad { addr, .. }
                        | InstData::AtomicRmw { args: [addr, _], .. }
                        | InstData::AtomicCas { args: [addr, _, _], .. } => {
                            let s = memory.slot_of_value(addr);
                            if s != NO_OWNER {
                                ever_read[s as usize] = true;
                                read_mask[s as usize] = ByteMask::ALL;
                            }
                        }
                        InstData::Call { .. } | InstData::TailCall { .. } | InstData::Invoke { .. } => {
                            for arg in body.inst_args(inst) {
                                let s = memory.slot_of_value(arg);
                                if s != NO_OWNER && !memory.escaped[s as usize] {
                                    ever_read[s as usize] = true;
                                    read_mask[s as usize] = ByteMask::ALL;
                                }
                            }
                        }
                        InstData::Store { flags, offset, args } => {
                            let (root, _) = root_of(body, args[1], i64::from(offset));
                            if flags.volatile {
                                if let Root::Slot(s) = root {
                                    ever_read[s as usize] = true;
                                } else {
                                    let s = memory.slot_of_value(args[1]);
                                    if s != NO_OWNER {
                                        ever_read[s as usize] = true;
                                    }
                                }
                            } else if let Root::Slot(s) = root
                                && !memory.escaped[s as usize]
                            {
                                ever_stored[s as usize] = true;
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
                    && ever_stored[s]
                    && (body.slots[StackSlot::new(s)].size as usize) <= SLOT_BYTES_MAX
                    && !read_mask[s].disjoint(ByteMask::ALL)
                    && tracked_slots.len() < 64
                {
                    tracked_idx[s] = tracked_slots.len() as u32;
                    tracked_slots.push(s);
                }
            }
        }
        large_idx.clear();
        large_idx.resize(slot_count, u8::MAX);
        let mut n_large = 0u8;
        if has_unescaped_slot {
            for s in 0..slot_count {
                if !memory.escaped[s] && (body.slots[StackSlot::new(s)].size as usize) > SLOT_BYTES_MAX && ever_read[s] && n_large < 64 {
                    large_idx[s] = n_large;
                    n_large += 1;
                }
            }
        }
        let n_tracked = tracked_slots.len();
        let n_blocks = body.blocks.len();
        large_live_out.clear();
        if n_large > 0 {
            large_use.clear();
            large_use.resize(n_blocks, 0);
            for &block in &cfg.rpo {
                let mut mask = 0u64;
                for &inst in &body.blocks[block].insts {
                    match body.insts[inst] {
                        InstData::Load { offset, addr, .. } => {
                            let (root, _) = root_of(body, addr, i64::from(offset));
                            let s = match root {
                                Root::Slot(s) => s,
                                _ => memory.slot_of_value(addr),
                            };
                            if s != NO_OWNER {
                                let li = large_idx[s as usize];
                                if li != u8::MAX {
                                    mask |= 1u64 << li;
                                }
                            }
                        }
                        InstData::Memcpy { args } | InstData::Memmove { args } => {
                            let (root, _) = root_of(body, args[1], 0);
                            let s = match root {
                                Root::Slot(s) => s,
                                _ => memory.slot_of_value(args[1]),
                            };
                            if s != NO_OWNER {
                                let li = large_idx[s as usize];
                                if li != u8::MAX {
                                    mask |= 1u64 << li;
                                }
                            }
                        }
                        InstData::AtomicLoad { addr, .. }
                        | InstData::AtomicRmw { args: [addr, _], .. }
                        | InstData::AtomicCas { args: [addr, _, _], .. } => {
                            let s = memory.slot_of_value(addr);
                            if s != NO_OWNER {
                                let li = large_idx[s as usize];
                                if li != u8::MAX {
                                    mask |= 1u64 << li;
                                }
                            }
                        }
                        InstData::Call { .. } | InstData::TailCall { .. } | InstData::Invoke { .. } => {
                            for arg in body.inst_args(inst) {
                                let s = memory.slot_of_value(arg);
                                if s != NO_OWNER && !memory.escaped[s as usize] {
                                    let li = large_idx[s as usize];
                                    if li != u8::MAX {
                                        mask |= 1u64 << li;
                                    }
                                }
                            }
                        }
                        InstData::Store { flags, offset, args } if flags.volatile => {
                            let (root, _) = root_of(body, args[1], i64::from(offset));
                            let s = match root {
                                Root::Slot(s) => s,
                                _ => memory.slot_of_value(args[1]),
                            };
                            if s != NO_OWNER {
                                let li = large_idx[s as usize];
                                if li != u8::MAX {
                                    mask |= 1u64 << li;
                                }
                            }
                        }
                        _ => {}
                    }
                }
                large_use[block.index()] = mask;
            }
            large_live_in.clear();
            large_live_in.resize(n_blocks, 0);
            large_live_out.resize(n_blocks, 0);
            loop {
                let mut dirty = false;
                for &block in cfg.rpo.iter().rev() {
                    let b_idx = block.index();
                    let Some(term) = body.terminator(block) else {
                        continue;
                    };
                    let mut out_m = 0u64;
                    crate::cfg::for_each_successor(body, term, |call| {
                        let succ = body.block_call(call).block.index();
                        out_m |= large_live_in[succ];
                    });
                    large_live_out[b_idx] = out_m;
                    let in_m = out_m | large_use[b_idx];
                    if in_m != large_live_in[b_idx] {
                        large_live_in[b_idx] = in_m;
                        dirty = true;
                    }
                }
                if !dirty {
                    break;
                }
            }
        }
        live_out.clear();
        if n_tracked > 0 && cfg.rpo.len() > 1 {
            let grid = n_blocks * n_tracked;
            use_mask.clear();
            use_mask.resize(grid, ByteMask::ZERO);
            kill.clear();
            kill.resize(grid, ByteMask::ZERO);
            for &block in &cfg.rpo {
                let base_i = block.index() * n_tracked;
                let insts = &body.blocks[block].insts;
                if let Some(&term_inst) = insts.last()
                    && matches!(body.insts[term_inst], InstData::TailCall { .. } | InstData::Invoke { .. })
                {
                    for arg in body.inst_args(term_inst) {
                        let s = memory.slot_of_value(arg);
                        if s != NO_OWNER && !memory.escaped[s as usize] {
                            let ti = tracked_idx[s as usize];
                            if ti != u32::MAX {
                                use_mask[base_i + ti as usize] = ByteMask::ALL;
                            }
                        }
                    }
                }
                if insts.len() < 2 {
                    continue;
                }
                for &inst in insts[..insts.len() - 1].iter().rev() {
                    match body.insts[inst] {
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
                        InstData::Call { .. } => {
                            for arg in body.inst_args(inst) {
                                let s = memory.slot_of_value(arg);
                                if s != NO_OWNER && !memory.escaped[s as usize] {
                                    let ti = tracked_idx[s as usize];
                                    if ti != u32::MAX {
                                        use_mask[base_i + ti as usize] = ByteMask::ALL;
                                    }
                                }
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
            let insts = &body.blocks[block].insts;
            if insts.len() < 2 {
                continue;
            }
            let term = body.insts[insts[insts.len() - 1]];
            let exits_func = matches!(
                term,
                InstData::Return { .. } | InstData::TailCall { .. } | InstData::Trap | InstData::Unreachable
            );
            if has_trackable_slot {
                if !live_out.is_empty() {
                    let base_i = block.index() * n_tracked;
                    for s in 0..slot_count {
                        let ti = tracked_idx[s];
                        dead_slots[s] = if ti != u32::MAX {
                            live_out[base_i + ti as usize].invert()
                        } else if exits_func && !memory.escaped[s] && (body.slots[StackSlot::new(s)].size as usize) <= SLOT_BYTES_MAX {
                            ByteMask::ALL
                        } else {
                            ByteMask::ZERO
                        };
                    }
                } else if exits_func {
                    for s in 0..slot_count {
                        dead_slots[s] = if !memory.escaped[s] && (body.slots[StackSlot::new(s)].size as usize) <= SLOT_BYTES_MAX {
                            ByteMask::ALL
                        } else {
                            ByteMask::ZERO
                        };
                    }
                } else {
                    dead_slots.fill(ByteMask::ZERO);
                }
            }
            let mut large_dead = if n_large > 0 { !large_live_out[block.index()] } else { 0 };
            if matches!(term, InstData::TailCall { .. } | InstData::Invoke { .. }) {
                let term_inst = insts[insts.len() - 1];
                for arg in body.inst_args(term_inst) {
                    let s = memory.slot_of_value(arg);
                    if s != NO_OWNER && !memory.escaped[s as usize] {
                        if has_trackable_slot {
                            dead_slots[s as usize] = ByteMask::ZERO;
                        }
                        let li = large_idx[s as usize];
                        if li != u8::MAX {
                            large_dead &= !(1u64 << li);
                        }
                    }
                }
            }
            dead_locs.clear();
            read_locs.clear();
            keep.clear();
            keep.resize(insts.len(), true);
            let mut block_changed = false;
            for idx in (0..insts.len() - 1).rev() {
                let inst = insts[idx];
                let data = body.insts[inst];
                match data {
                    InstData::Store { flags, offset, args } if !flags.volatile => {
                        let size = body.value_type(args[0]).bytes();
                        let (root, off) = root_of(body, args[1], i64::from(offset));
                        let self_loc = Loc { root, offset: off, size };
                        if is_redundant_self_store(body, &memory, insts, idx, args[0], self_loc) {
                            keep[idx] = false;
                            block_changed = true;
                            continue;
                        }
                        if let Root::Slot(s) = root
                            && !memory.escaped[s as usize]
                        {
                            let li = large_idx[s as usize];
                            if (!ever_read[s as usize] || (li != u8::MAX && ((large_dead >> li) & 1) != 0))
                                && slot_in_bounds(body, s, off, u64::from(size))
                            {
                                keep[idx] = false;
                                block_changed = true;
                                continue;
                            }
                            if let Some(m) = slot_range(body, s, off, size as usize) {
                                if m.disjoint(read_mask[s as usize]) || m.is_subset_of(dead_slots[s as usize]) {
                                    keep[idx] = false;
                                    block_changed = true;
                                    continue;
                                }
                                dead_slots[s as usize].union_assign(m);
                                continue;
                            }
                        }
                        let loc = Loc { root, offset: off, size };
                        if covered_by_locs(dead_locs, root, off, size) {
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
                            let li = large_idx[s as usize];
                            if li != u8::MAX {
                                large_dead &= !(1u64 << li);
                            }
                        }
                        dead_locs.clear();
                        read_locs.clear();
                    }
                    InstData::Memset { args } => {
                        let len_opt = iconst_of(body, args[2]).and_then(|l| usize::try_from(l).ok());
                        let (root, off) = root_of(body, args[0], 0);
                        if let Root::Slot(s) = root
                            && !memory.escaped[s as usize]
                            && let Some(len) = len_opt
                        {
                            let li = large_idx[s as usize];
                            if (!ever_read[s as usize] || (li != u8::MAX && ((large_dead >> li) & 1) != 0))
                                && slot_in_bounds(body, s, off, len as u64)
                            {
                                keep[idx] = false;
                                block_changed = true;
                                continue;
                            }
                            if let Some(m) = slot_range(body, s, off, len) {
                                if m.disjoint(read_mask[s as usize]) || m.is_subset_of(dead_slots[s as usize]) {
                                    keep[idx] = false;
                                    block_changed = true;
                                    continue;
                                }
                                dead_slots[s as usize].union_assign(m);
                                continue;
                            }
                        }
                        if let Some(len) = len_opt
                            && let Ok(sz) = u32::try_from(len)
                        {
                            if covered_by_locs(dead_locs, root, off, sz) {
                                keep[idx] = false;
                                block_changed = true;
                                continue;
                            }
                            if dead_locs.len() < DEAD_LOCS_MAX {
                                dead_locs.push(Loc {
                                    root,
                                    offset: off,
                                    size: sz,
                                });
                            }
                        }
                    }
                    InstData::Memcpy { args } | InstData::Memmove { args } => {
                        let len_opt = iconst_of(body, args[2]).and_then(|l| usize::try_from(l).ok());
                        let (dst_root, dst_off) = root_of(body, args[0], 0);
                        let (src_root, src_off) = root_of(body, args[1], 0);
                        let src_safe = if let Some(len) = len_opt {
                            if len == 0 {
                                true
                            } else {
                                match src_root {
                                    Root::Slot(ss) => slot_in_bounds(body, ss, src_off, len as u64),
                                    Root::Data(d) => data_in_bounds(module, d, src_off, len as u64),
                                    Root::Value(_) => {
                                        let noalias_ok = src_off >= 0
                                            && memory.noalias_param_bytes(args[1], noalias).is_some_and(|b| {
                                                u64::try_from(src_off)
                                                    .ok()
                                                    .and_then(|s| s.checked_add(len as u64))
                                                    .is_some_and(|e| e <= u64::from(b))
                                            });
                                        noalias_ok
                                            || u32::try_from(len)
                                                .ok()
                                                .is_some_and(|sz| covered_by_locs(read_locs, src_root, src_off, sz))
                                    }
                                }
                            }
                        } else {
                            false
                        };
                        if dst_root == src_root
                            && dst_off == src_off
                            && let Some(len) = len_opt
                            && (src_safe || matches!(dst_root, Root::Slot(s) if slot_in_bounds(body, s, dst_off, len as u64)))
                        {
                            keep[idx] = false;
                            block_changed = true;
                            continue;
                        }
                        if let Root::Slot(s) = dst_root
                            && !memory.escaped[s as usize]
                            && let Some(len) = len_opt
                        {
                            let li = large_idx[s as usize];
                            if src_safe
                                && (!ever_read[s as usize] || (li != u8::MAX && ((large_dead >> li) & 1) != 0))
                                && slot_in_bounds(body, s, dst_off, len as u64)
                            {
                                keep[idx] = false;
                                block_changed = true;
                                continue;
                            }
                            if let Some(m) = slot_range(body, s, dst_off, len) {
                                if src_safe && (m.disjoint(read_mask[s as usize]) || m.is_subset_of(dead_slots[s as usize])) {
                                    keep[idx] = false;
                                    block_changed = true;
                                    continue;
                                }
                                dead_slots[s as usize].union_assign(m);
                            } else if let Ok(sz) = u32::try_from(len) {
                                if src_safe && covered_by_locs(dead_locs, dst_root, dst_off, sz) {
                                    keep[idx] = false;
                                    block_changed = true;
                                    continue;
                                }
                                if dead_locs.len() < DEAD_LOCS_MAX {
                                    dead_locs.push(Loc {
                                        root: dst_root,
                                        offset: dst_off,
                                        size: sz,
                                    });
                                }
                            }
                        } else if let Some(len) = len_opt
                            && let Ok(sz) = u32::try_from(len)
                        {
                            if src_safe && covered_by_locs(dead_locs, dst_root, dst_off, sz) {
                                keep[idx] = false;
                                block_changed = true;
                                continue;
                            }
                            if dead_locs.len() < DEAD_LOCS_MAX {
                                dead_locs.push(Loc {
                                    root: dst_root,
                                    offset: dst_off,
                                    size: sz,
                                });
                            }
                        }
                        match src_root {
                            Root::Slot(s) if !memory.escaped[s as usize] => {
                                let li = large_idx[s as usize];
                                if li != u8::MAX {
                                    large_dead &= !(1u64 << li);
                                }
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
                                    let li = large_idx[s as usize];
                                    if li != u8::MAX {
                                        large_dead &= !(1u64 << li);
                                    }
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
                            if read_locs.len() < DEAD_LOCS_MAX {
                                read_locs.push(src_loc);
                            }
                        } else {
                            dead_locs.clear();
                        }
                    }
                    InstData::Load { ty, flags, offset, addr } => {
                        let size = ty.bytes();
                        let (root, off) = root_of(body, addr, i64::from(offset));
                        match root {
                            Root::Slot(s) if !memory.escaped[s as usize] => {
                                let li = large_idx[s as usize];
                                if li != u8::MAX {
                                    large_dead &= !(1u64 << li);
                                }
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
                                    let li = large_idx[s as usize];
                                    if li != u8::MAX {
                                        large_dead &= !(1u64 << li);
                                    }
                                    dead_slots[s as usize] = ByteMask::ZERO;
                                }
                            }
                            _ => {}
                        }
                        if flags.volatile {
                            dead_locs.clear();
                            read_locs.clear();
                        } else {
                            let loc = Loc { root, offset: off, size };
                            dead_locs.retain(|entry| !memory.may_alias(*entry, loc));
                            if read_locs.len() < DEAD_LOCS_MAX {
                                read_locs.push(loc);
                            }
                        }
                    }
                    InstData::Call { callee, .. } => {
                        let may_unwind = call_may_unwind(callee, nounwind);
                        dead_locs.retain(|entry| !memory.call_observes(*entry, may_unwind));
                        for arg in body.inst_args(inst) {
                            let s = memory.slot_of_value(arg);
                            if s != NO_OWNER && !memory.escaped[s as usize] {
                                if has_trackable_slot {
                                    dead_slots[s as usize] = ByteMask::ZERO;
                                }
                                let li = large_idx[s as usize];
                                if li != u8::MAX {
                                    large_dead &= !(1u64 << li);
                                }
                                dead_locs.retain(|entry| memory.slot_of(*entry) != s);
                            }
                        }
                        read_locs.clear();
                    }
                    InstData::AtomicLoad { addr, .. }
                    | InstData::AtomicStore { args: [_, addr], .. }
                    | InstData::AtomicRmw { args: [addr, _], .. }
                    | InstData::AtomicCas { args: [addr, _, _], .. } => {
                        dead_locs.clear();
                        read_locs.clear();
                        let s = memory.slot_of_value(addr);
                        if s != NO_OWNER {
                            if has_trackable_slot {
                                dead_slots[s as usize] = ByteMask::ZERO;
                            }
                            let li = large_idx[s as usize];
                            if li != u8::MAX {
                                large_dead &= !(1u64 << li);
                            }
                        }
                    }
                    InstData::Fence { .. } => {
                        dead_locs.clear();
                        read_locs.clear();
                    }
                    InstData::Arm { .. } | InstData::X86 { .. } => {
                        read_locs.clear();
                    }
                    InstData::Invoke { .. } => {
                        dead_locs.clear();
                        read_locs.clear();
                        if has_trackable_slot {
                            dead_slots.fill(ByteMask::ZERO);
                        }
                    }
                    _ => {}
                }
            }
            if block_changed {
                let mut i = 0usize;
                body.blocks[block].insts.retain(|_| {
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
