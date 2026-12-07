use nanorust_ir::{Block, BlockCall, Body, Inst, InstData};

pub const NONE: u32 = u32::MAX;

pub fn for_each_successor(body: &Body, inst: Inst, mut f: impl FnMut(BlockCall)) {
    match &body.insts[inst.index()] {
        InstData::Jump { dest } => f(*dest),
        InstData::Brif { then_dest, else_dest, .. } => {
            f(*then_dest);
            f(*else_dest);
        }
        InstData::Switch { table, .. } => {
            let data = &body.jump_tables[table.index()];
            for case in &data.cases {
                f(case.1);
            }
            f(data.default);
        }
        InstData::Invoke { normal, cleanup, .. } => {
            f(*normal);
            f(*cleanup);
        }
        _ => {}
    }
}

pub fn for_each_successor_block(body: &Body, block: Block, mut f: impl FnMut(Block)) {
    if let Some(term) = body.terminator(block) {
        for_each_successor(body, term, |call| f(body.block_calls[call.index()].block));
    }
}

pub struct Cfg {
    pub rpo: Vec<Block>,
    pub order: Vec<u32>,
    pred_start: Vec<u32>,
    pred_list: Vec<Block>,
    pub edges_in: Vec<u32>,
    pub idom: Vec<u32>,
    child_start: Vec<u32>,
    child_list: Vec<Block>,
}

impl Cfg {
    pub fn new(body: &Body) -> Cfg {
        let count = body.blocks.len();
        let entry = body.entry();
        let mut succ_start: Vec<u32> = vec![0; count + 1];
        let mut succ_list: Vec<Block> = Vec::with_capacity(body.layout.len() * 2);
        let mut edges_in = vec![0u32; count];
        let mut seen_succ: Vec<u32> = vec![0; count];
        for (block, start) in succ_start.iter_mut().enumerate().take(count) {
            *start = succ_list.len() as u32;
            let b = Block::new(block);
            let stamp = (block as u32) + 1;
            for_each_successor_block(body, b, |succ| {
                let s = succ.index();
                if seen_succ[s] != stamp {
                    seen_succ[s] = stamp;
                    succ_list.push(succ);
                }
            });
        }
        succ_start[count] = succ_list.len() as u32;
        let succs = |block: Block| -> &[Block] { &succ_list[succ_start[block.index()] as usize..succ_start[block.index() + 1] as usize] };
        let mut post: Vec<Block> = Vec::with_capacity(body.layout.len());
        let mut visited = vec![false; count];
        let mut stack: Vec<(Block, u32)> = vec![(entry, 0)];
        visited[entry.index()] = true;
        while let Some((block, next)) = stack.pop() {
            let list = succs(block);
            if (next as usize) < list.len() {
                stack.push((block, next + 1));
                let succ = list[next as usize];
                if !visited[succ.index()] {
                    visited[succ.index()] = true;
                    stack.push((succ, 0));
                }
            } else {
                post.push(block);
            }
        }
        post.reverse();
        let rpo = post;
        let mut order = vec![NONE; count];
        for (index, block) in rpo.iter().enumerate() {
            order[block.index()] = index as u32;
        }
        let mut pred_count = vec![0u32; count + 1];
        for block in &rpo {
            for succ in succs(*block) {
                pred_count[succ.index()] += 1;
            }
            if let Some(term) = body.terminator(*block) {
                for_each_successor(body, term, |call| edges_in[body.block_calls[call.index()].block.index()] += 1);
            }
        }
        let mut pred_start = vec![0u32; count + 1];
        for block in 0..count {
            pred_start[block + 1] = pred_start[block] + pred_count[block];
        }
        let mut fill = pred_start.clone();
        let mut pred_list = vec![Block(0); pred_start[count] as usize];
        for block in &rpo {
            for succ in succs(*block) {
                pred_list[fill[succ.index()] as usize] = *block;
                fill[succ.index()] += 1;
            }
        }
        let mut idom = vec![NONE; count];
        idom[entry.index()] = entry.0;
        let mut changed = true;
        while changed {
            changed = false;
            for block in rpo.iter().skip(1) {
                let mut new_idom = NONE;
                for pred in &pred_list[pred_start[block.index()] as usize..pred_start[block.index() + 1] as usize] {
                    if idom[pred.index()] == NONE {
                        continue;
                    }
                    new_idom = if new_idom == NONE {
                        pred.0
                    } else {
                        intersect(&idom, &order, pred.0, new_idom)
                    };
                }
                if new_idom != NONE && idom[block.index()] != new_idom {
                    idom[block.index()] = new_idom;
                    changed = true;
                }
            }
        }
        let mut child_count = vec![0u32; count + 1];
        for block in rpo.iter().skip(1) {
            child_count[idom[block.index()] as usize] += 1;
        }
        let mut child_start = vec![0u32; count + 1];
        for block in 0..count {
            child_start[block + 1] = child_start[block] + child_count[block];
        }
        let mut fill = child_start.clone();
        let mut child_list = vec![Block(0); child_start[count] as usize];
        for block in rpo.iter().skip(1) {
            let parent = idom[block.index()] as usize;
            child_list[fill[parent] as usize] = *block;
            fill[parent] += 1;
        }
        Cfg {
            rpo,
            order,
            pred_start,
            pred_list,
            edges_in,
            idom,
            child_start,
            child_list,
        }
    }

    pub fn preds(&self, block: Block) -> &[Block] {
        &self.pred_list[self.pred_start[block.index()] as usize..self.pred_start[block.index() + 1] as usize]
    }

    pub fn children(&self, block: Block) -> &[Block] {
        &self.child_list[self.child_start[block.index()] as usize..self.child_start[block.index() + 1] as usize]
    }

    pub fn reachable(&self, block: Block) -> bool {
        self.order[block.index()] != NONE
    }

    pub fn dominates(&self, a: Block, b: Block) -> bool {
        if !self.reachable(a) || !self.reachable(b) {
            return false;
        }
        let mut current = b.0;
        loop {
            if current == a.0 {
                return true;
            }
            let up = self.idom[current as usize];
            if up == current {
                return false;
            }
            if self.order[up as usize] < self.order[a.index()] {
                return false;
            }
            current = up;
        }
    }

    pub fn idom_of(&self, block: Block) -> Option<Block> {
        let up = self.idom[block.index()];
        if up == NONE || up == block.0 { None } else { Some(Block(up)) }
    }

    pub fn frontiers(&self) -> Vec<Vec<Block>> {
        let mut frontiers: Vec<Vec<Block>> = vec![Vec::new(); self.order.len()];
        for block in &self.rpo {
            let preds = self.preds(*block);
            if preds.len() < 2 {
                continue;
            }
            let stop = self.idom[block.index()];
            for pred in preds {
                let mut runner = pred.0;
                while runner != stop && runner != NONE {
                    let list = &mut frontiers[runner as usize];
                    if list.last() != Some(block) {
                        list.push(*block);
                    }
                    let up = self.idom[runner as usize];
                    if up == runner {
                        break;
                    }
                    runner = up;
                }
            }
        }
        frontiers
    }
}

fn intersect(idom: &[u32], order: &[u32], mut a: u32, mut b: u32) -> u32 {
    while a != b {
        while order[a as usize] > order[b as usize] {
            a = idom[a as usize];
        }
        while order[b as usize] > order[a as usize] {
            b = idom[b as usize];
        }
    }
    a
}
