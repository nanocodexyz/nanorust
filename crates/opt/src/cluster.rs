use crate::alias::{Root, root_of};
use nanorust_ir::{Body, Inst, InstData};
use nanorust_sim_core::{Canary, armed};

pub const RUN_ACCESSES_MIN: usize = 4;
pub const RUN_ACCESSES_MAX: usize = 16;

#[derive(Clone, Copy)]
struct Access {
    inst: Inst,
    store: bool,
    root: Root,
    rank: usize,
    offset: i128,
    bytes: i128,
}

impl Access {
    fn disjoint(self, other: Access) -> bool {
        self.root == other.root && (self.offset + self.bytes <= other.offset || other.offset + other.bytes <= self.offset)
    }

    fn continued_by(self, next: Access) -> bool {
        self.store == next.store && self.root == next.root && self.offset + self.bytes == next.offset
    }
}

pub fn run(body: &mut Body) -> bool {
    let mut changed = false;
    let mut accesses: Vec<Access> = Vec::with_capacity(RUN_ACCESSES_MAX);
    let mut order: Vec<usize> = Vec::with_capacity(RUN_ACCESSES_MAX);
    for layout_index in 0..body.layout.len() {
        let block = body.layout[layout_index];
        let len = body.blocks[block].insts.len();
        let mut start = 0;
        while start < len {
            let mut end = start;
            while end < len && is_access(body, body.blocks[block].insts[end]) {
                end += 1;
            }
            if end == start {
                start += 1;
                continue;
            }
            if (RUN_ACCESSES_MIN..=RUN_ACCESSES_MAX).contains(&(end - start)) {
                accesses.clear();
                for slot in start..end {
                    let access = access_of(body, body.blocks[block].insts[slot], &accesses);
                    accesses.push(access);
                }
                if plan(&accesses, &mut order) {
                    assert_eq!(order.len(), end - start);
                    for (slot, &index) in order.iter().enumerate() {
                        body.blocks[block].insts[start + slot] = accesses[index].inst;
                    }
                    changed = true;
                }
            }
            start = end;
        }
    }
    changed
}

fn is_access(body: &Body, inst: Inst) -> bool {
    match body.insts[inst] {
        InstData::Load { flags, .. } | InstData::Store { flags, .. } => !flags.volatile,
        _ => false,
    }
}

fn access_of(body: &Body, inst: Inst, earlier: &[Access]) -> Access {
    let (store, addr, offset, ty) = match body.insts[inst] {
        InstData::Load { ty, offset, addr, .. } => (false, addr, offset, ty),
        InstData::Store { offset, args, .. } => (true, args[1], offset, body.values[args[0]].ty),
        _ => unreachable!("runs hold only loads and stores"),
    };
    let (root, offset) = root_of(body, addr, i64::from(offset));
    let rank = earlier
        .iter()
        .find(|access| access.root == root)
        .map_or(earlier.len(), |access| access.rank);
    Access {
        inst,
        store,
        root,
        rank,
        offset: i128::from(offset),
        bytes: i128::from(ty.bytes()),
    }
}

fn plan(accesses: &[Access], order: &mut Vec<usize>) -> bool {
    assert!(accesses.len() <= RUN_ACCESSES_MAX);
    order.clear();
    order.extend((0..accesses.len()).filter(|&index| !accesses[index].store));
    let loads = order.len();
    order.extend((0..accesses.len()).filter(|&index| accesses[index].store));
    if loads == 0 || loads == accesses.len() {
        return false;
    }
    order[..loads].sort_by_key(|&index| (accesses[index].rank, accesses[index].offset));
    order[loads..].sort_by_key(|&index| (accesses[index].rank, accesses[index].offset));
    let before = (1..accesses.len())
        .filter(|&slot| accesses[slot - 1].continued_by(accesses[slot]))
        .count();
    let after = (1..order.len())
        .filter(|&slot| accesses[order[slot - 1]].continued_by(accesses[order[slot]]))
        .count();
    if after <= before {
        return false;
    }
    let mut position = [0usize; RUN_ACCESSES_MAX];
    for (slot, &index) in order.iter().enumerate() {
        position[index] = slot;
    }
    let ignore_overlap = armed(Canary::OptClusterIgnoresOverlap);
    for first in 0..accesses.len() {
        for second in first + 1..accesses.len() {
            let (a, b) = (accesses[first], accesses[second]);
            let swapped = position[second] < position[first];
            if swapped && (a.store || b.store) && !a.disjoint(b) && !ignore_overlap {
                return false;
            }
        }
    }
    true
}
