use nanorust_ir::{Block, BlockCall, Body, Inst, InstData};
use std::cell::RefCell;
use std::ops::Deref;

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

struct CfgBuildScratch {
    succ_start: Vec<u32>,
    succ_end: Vec<u32>,
    succ_list: Vec<Block>,
    seen_succ: Vec<u32>,
    seen_gen: u32,
    visited: Vec<u32>,
    visit_gen: u32,
    stack: Vec<(Block, u32)>,
    counts: Vec<u32>,
    fill: Vec<u32>,
}

impl CfgBuildScratch {
    fn new() -> Self {
        Self {
            succ_start: Vec::new(),
            succ_end: Vec::new(),
            succ_list: Vec::new(),
            seen_succ: Vec::new(),
            seen_gen: 0,
            visited: Vec::new(),
            visit_gen: 0,
            stack: Vec::new(),
            counts: Vec::new(),
            fill: Vec::new(),
        }
    }
}

thread_local! {
    static CFG_BUILD: RefCell<CfgBuildScratch> = RefCell::new(CfgBuildScratch::new());
    static CFG_POOL: RefCell<Vec<Cfg>> = const { RefCell::new(Vec::new()) };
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

pub struct PooledCfg {
    cfg: Option<Cfg>,
}

impl PooledCfg {
    #[allow(dead_code)]
    pub fn rebuild(&mut self, body: &Body) {
        self.cfg.as_mut().expect("pooled cfg").rebuild(body);
    }
}

impl Deref for PooledCfg {
    type Target = Cfg;

    fn deref(&self) -> &Cfg {
        self.cfg.as_ref().expect("pooled cfg")
    }
}

impl Drop for PooledCfg {
    fn drop(&mut self) {
        if let Some(cfg) = self.cfg.take() {
            CFG_POOL.with(|pool| {
                let mut pool = pool.borrow_mut();
                if pool.len() < 4 {
                    pool.push(cfg);
                }
            });
        }
    }
}

pub fn borrow_cfg(body: &Body) -> PooledCfg {
    let mut cfg = CFG_POOL.with(|pool| pool.borrow_mut().pop()).unwrap_or_else(Cfg::empty);
    cfg.rebuild(body);
    PooledCfg { cfg: Some(cfg) }
}

impl Cfg {
    fn empty() -> Cfg {
        Cfg {
            rpo: Vec::new(),
            order: Vec::new(),
            pred_start: Vec::new(),
            pred_list: Vec::new(),
            edges_in: Vec::new(),
            idom: Vec::new(),
            child_start: Vec::new(),
            child_list: Vec::new(),
        }
    }

    #[allow(dead_code)]
    pub fn new(body: &Body) -> Cfg {
        let mut cfg = Cfg::empty();
        cfg.rebuild(body);
        cfg
    }

    pub fn rebuild(&mut self, body: &Body) {
        let count = body.blocks.len();
        let entry = body.entry();
        if body.layout.len() == 1 {
            let mut has_succ = false;
            for_each_successor_block(body, entry, |_| has_succ = true);
            if !has_succ {
                self.rpo.clear();
                self.rpo.push(entry);
                self.order.clear();
                self.order.resize(count, NONE);
                self.order[entry.index()] = 0;
                self.edges_in.clear();
                self.edges_in.resize(count, 0);
                self.pred_start.clear();
                self.pred_start.resize(count + 1, 0);
                self.pred_list.clear();
                self.idom.clear();
                self.idom.resize(count, NONE);
                self.idom[entry.index()] = entry.0;
                self.child_start.clear();
                self.child_start.resize(count + 1, 0);
                self.child_list.clear();
                return;
            }
        }
        CFG_BUILD.with(|cell| {
            let mut sc = cell.borrow_mut();
            sc.succ_start.clear();
            sc.succ_start.resize(count, 0);
            sc.succ_end.clear();
            sc.succ_end.resize(count, 0);
            sc.succ_list.clear();
            if sc.seen_succ.len() < count {
                sc.seen_succ.resize(count, 0);
            }
            for &b in &body.layout {
                let bi = b.index();
                sc.succ_start[bi] = sc.succ_list.len() as u32;
                sc.seen_gen = sc.seen_gen.wrapping_add(1);
                if sc.seen_gen == 0 {
                    sc.seen_succ.fill(0);
                    sc.seen_gen = 1;
                }
                let stamp = sc.seen_gen;
                for_each_successor_block(body, b, |succ| {
                    let s = succ.index();
                    if sc.seen_succ[s] != stamp {
                        sc.seen_succ[s] = stamp;
                        sc.succ_list.push(succ);
                    }
                });
                sc.succ_end[bi] = sc.succ_list.len() as u32;
            }
            if sc.visited.len() < count {
                sc.visited.resize(count, 0);
            }
            sc.visit_gen = sc.visit_gen.wrapping_add(1);
            if sc.visit_gen == 0 {
                sc.visited.fill(0);
                sc.visit_gen = 1;
            }
            let vgen = sc.visit_gen;
            self.rpo.clear();
            sc.stack.clear();
            sc.stack.push((entry, 0));
            sc.visited[entry.index()] = vgen;
            while let Some((block, next)) = sc.stack.pop() {
                let s = sc.succ_start[block.index()] as usize;
                let e = sc.succ_end[block.index()] as usize;
                let len = e - s;
                if (next as usize) < len {
                    sc.stack.push((block, next + 1));
                    let succ = sc.succ_list[s + next as usize];
                    if sc.visited[succ.index()] != vgen {
                        sc.visited[succ.index()] = vgen;
                        sc.stack.push((succ, 0));
                    }
                } else {
                    self.rpo.push(block);
                }
            }
            self.rpo.reverse();
            self.order.clear();
            self.order.resize(count, NONE);
            for (index, block) in self.rpo.iter().enumerate() {
                self.order[block.index()] = index as u32;
            }
            self.edges_in.clear();
            self.edges_in.resize(count, 0);
            sc.counts.clear();
            sc.counts.resize(count + 1, 0);
            for &block in &self.rpo {
                let s = sc.succ_start[block.index()] as usize;
                let e = sc.succ_end[block.index()] as usize;
                for idx in s..e {
                    let succ = sc.succ_list[idx];
                    sc.counts[succ.index()] += 1;
                }
                if let Some(term) = body.terminator(block) {
                    for_each_successor(body, term, |call| {
                        self.edges_in[body.block_calls[call.index()].block.index()] += 1;
                    });
                }
            }
            self.pred_start.clear();
            self.pred_start.resize(count + 1, 0);
            for block in 0..count {
                self.pred_start[block + 1] = self.pred_start[block] + sc.counts[block];
            }
            sc.fill.clear();
            sc.fill.extend_from_slice(&self.pred_start);
            self.pred_list.clear();
            self.pred_list.resize(self.pred_start[count] as usize, Block(0));
            for &block in &self.rpo {
                let s = sc.succ_start[block.index()] as usize;
                let e = sc.succ_end[block.index()] as usize;
                for idx in s..e {
                    let succ = sc.succ_list[idx];
                    let pos = sc.fill[succ.index()] as usize;
                    self.pred_list[pos] = block;
                    sc.fill[succ.index()] += 1;
                }
            }
            self.idom.clear();
            self.idom.resize(count, NONE);
            self.idom[entry.index()] = entry.0;
            let mut changed = true;
            while changed {
                changed = false;
                for &block in self.rpo.iter().skip(1) {
                    let mut new_idom = NONE;
                    let ps = self.pred_start[block.index()] as usize;
                    let pe = self.pred_start[block.index() + 1] as usize;
                    for &pred in &self.pred_list[ps..pe] {
                        if self.idom[pred.index()] == NONE {
                            continue;
                        }
                        new_idom = if new_idom == NONE {
                            pred.0
                        } else {
                            intersect(&self.idom, &self.order, pred.0, new_idom)
                        };
                    }
                    if new_idom != NONE && self.idom[block.index()] != new_idom {
                        self.idom[block.index()] = new_idom;
                        changed = true;
                    }
                }
            }
            sc.counts.clear();
            sc.counts.resize(count + 1, 0);
            for &block in self.rpo.iter().skip(1) {
                sc.counts[self.idom[block.index()] as usize] += 1;
            }
            self.child_start.clear();
            self.child_start.resize(count + 1, 0);
            for block in 0..count {
                self.child_start[block + 1] = self.child_start[block] + sc.counts[block];
            }
            sc.fill.clear();
            sc.fill.extend_from_slice(&self.child_start);
            self.child_list.clear();
            self.child_list.resize(self.child_start[count] as usize, Block(0));
            for &block in self.rpo.iter().skip(1) {
                let parent = self.idom[block.index()] as usize;
                let pos = sc.fill[parent] as usize;
                self.child_list[pos] = block;
                sc.fill[parent] += 1;
            }
        });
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
