use nanorust_ir::{Block, Body};

pub const NONE: u32 = u32::MAX;

pub struct Cfg {
    pub rpo: Vec<Block>,
    pub order: Vec<u32>,
    pub preds: Vec<Vec<Block>>,
    pub edges_in: Vec<u32>,
    pub idom: Vec<u32>,
    pub children: Vec<Vec<Block>>,
}

impl Cfg {
    pub fn new(body: &Body) -> Cfg {
        let count = body.blocks.len();
        let entry = body.entry();
        let mut preds: Vec<Vec<Block>> = vec![Vec::new(); count];
        let mut edges_in = vec![0u32; count];
        let mut post: Vec<Block> = Vec::new();
        let mut visited = vec![false; count];
        let mut stack: Vec<(Block, usize)> = vec![(entry, 0)];
        let mut succs_of: Vec<Vec<Block>> = vec![Vec::new(); count];
        for block in &body.layout {
            succs_of[block.index()] = body.successor_blocks(*block);
        }
        visited[entry.index()] = true;
        while let Some((block, next)) = stack.pop() {
            let succs = &succs_of[block.index()];
            if next < succs.len() {
                stack.push((block, next + 1));
                let succ = succs[next];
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
        for block in &rpo {
            for succ in &succs_of[block.index()] {
                edges_in[succ.index()] += 1;
                if !preds[succ.index()].contains(block) {
                    preds[succ.index()].push(*block);
                }
            }
        }
        let mut idom = vec![NONE; count];
        idom[entry.index()] = entry.0;
        let mut changed = true;
        while changed {
            changed = false;
            for block in rpo.iter().skip(1) {
                let mut new_idom = NONE;
                for pred in &preds[block.index()] {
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
        let mut children: Vec<Vec<Block>> = vec![Vec::new(); count];
        for block in rpo.iter().skip(1) {
            children[idom[block.index()] as usize].push(*block);
        }
        Cfg {
            rpo,
            order,
            preds,
            edges_in,
            idom,
            children,
        }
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
            let preds = &self.preds[block.index()];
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
