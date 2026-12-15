use nanorust_index::{IndexSlice, IndexVec};
use nanorust_ir::{Block, BlockCall, Body, Inst, InstData};
use std::cell::RefCell;
use std::ops::{Deref, Index};

pub const NONE: u32 = u32::MAX;
pub const NO_BLOCK: Block = Block(NONE);

pub fn for_each_successor(body: &Body, inst: Inst, mut f: impl FnMut(BlockCall)) {
    match &body.insts[inst] {
        InstData::Jump { dest } => f(*dest),
        InstData::Brif { then_dest, else_dest, .. } => {
            f(*then_dest);
            f(*else_dest);
        }
        InstData::Switch { table, .. } => {
            let data = &body.jump_tables[*table];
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
        for_each_successor(body, term, |call| f(body.block_calls[call].block));
    }
}

struct CfgBuildScratch {
    succ_start: IndexVec<Block, u32>,
    succ_end: IndexVec<Block, u32>,
    succ_list: Vec<Block>,
    raw_start: Vec<u32>,
    raw_end: Vec<u32>,
    seen_succ: IndexVec<Block, u32>,
    seen_gen: u32,
    visited: IndexVec<Block, u32>,
    visit_gen: u32,
    stack: Vec<(Block, u32)>,
    counts: Vec<u32>,
    fill: Vec<u32>,
}

impl CfgBuildScratch {
    fn new() -> Self {
        Self {
            succ_start: IndexVec::new(),
            succ_end: IndexVec::new(),
            succ_list: Vec::new(),
            raw_start: Vec::new(),
            raw_end: Vec::new(),
            seen_succ: IndexVec::new(),
            seen_gen: 0,
            visited: IndexVec::new(),
            visit_gen: 0,
            stack: Vec::new(),
            counts: Vec::new(),
            fill: Vec::new(),
        }
    }
}

struct FrontierBuildScratch {
    last_block: IndexVec<Block, Block>,
    counts: IndexVec<Block, u32>,
    fill: IndexVec<Block, u32>,
    pairs: Vec<(Block, Block)>,
}

impl FrontierBuildScratch {
    const fn new() -> Self {
        Self {
            last_block: IndexVec::new(),
            counts: IndexVec::new(),
            fill: IndexVec::new(),
            pairs: Vec::new(),
        }
    }
}

pub struct Frontiers {
    start: Vec<u32>,
    list: Vec<Block>,
}

impl Frontiers {
    fn empty() -> Self {
        Self {
            start: Vec::new(),
            list: Vec::new(),
        }
    }
}

impl Index<Block> for Frontiers {
    type Output = [Block];

    fn index(&self, block: Block) -> &[Block] {
        &self.list[self.start[block.index()] as usize..self.start[block.index() + 1] as usize]
    }
}

pub struct PooledFrontiers {
    frontiers: Option<Frontiers>,
}

impl Deref for PooledFrontiers {
    type Target = Frontiers;

    fn deref(&self) -> &Frontiers {
        self.frontiers.as_ref().expect("pooled frontiers")
    }
}

impl Index<Block> for PooledFrontiers {
    type Output = [Block];

    fn index(&self, block: Block) -> &[Block] {
        &self.frontiers.as_ref().expect("pooled frontiers")[block]
    }
}

impl Drop for PooledFrontiers {
    fn drop(&mut self) {
        if let Some(frontiers) = self.frontiers.take() {
            FRONTIERS_POOL.with(|pool| {
                let mut pool = pool.borrow_mut();
                if pool.len() < 4 {
                    pool.push(frontiers);
                }
            });
        }
    }
}

thread_local! {
    static CFG_BUILD: RefCell<CfgBuildScratch> = RefCell::new(CfgBuildScratch::new());
    static CFG_POOL: RefCell<Vec<Cfg>> = const { RefCell::new(Vec::new()) };
    static FRONTIER_BUILD: RefCell<FrontierBuildScratch> = const { RefCell::new(FrontierBuildScratch::new()) };
    static FRONTIERS_POOL: RefCell<Vec<Frontiers>> = const { RefCell::new(Vec::new()) };
}

pub struct Cfg {
    pub rpo: Vec<Block>,
    pub order: IndexVec<Block, u32>,
    pred_start: Vec<u32>,
    pred_list: Vec<Block>,
    pub edges_in: IndexVec<Block, u32>,
    pub idom: IndexVec<Block, Block>,
    child_start: Vec<u32>,
    child_list: Vec<Block>,
    cached_block_count: usize,
    cached_entry: Block,
    cached_layout: Vec<Block>,
    cached_succ_end: Vec<u32>,
    cached_raw_succs: Vec<Block>,
}

pub struct PooledCfg {
    cfg: Option<Cfg>,
}

impl PooledCfg {
    #[allow(dead_code)]
    pub fn rebuild(&mut self, body: &Body) {
        let cfg = self.cfg.as_mut().expect("pooled cfg");
        if !cfg.matches(body) {
            cfg.rebuild(body);
        }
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

pub fn fill_rpo(body: &Body, out: &mut Vec<Block>) {
    out.clear();
    if body.layout.is_empty() {
        return;
    }
    let entry = body.entry();
    if body.layout.len() == 1 {
        out.push(entry);
        return;
    }
    let count = body.blocks.len();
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
            sc.succ_start[b] = sc.succ_list.len() as u32;
            sc.seen_gen = sc.seen_gen.wrapping_add(1);
            if sc.seen_gen == 0 {
                sc.seen_succ.raw.fill(0);
                sc.seen_gen = 1;
            }
            let stamp = sc.seen_gen;
            for_each_successor_block(body, b, |succ| {
                if sc.seen_succ[succ] != stamp {
                    sc.seen_succ[succ] = stamp;
                    sc.succ_list.push(succ);
                }
            });
            sc.succ_end[b] = sc.succ_list.len() as u32;
        }
        if sc.visited.len() < count {
            sc.visited.resize(count, 0);
        }
        sc.visit_gen = sc.visit_gen.wrapping_add(1);
        if sc.visit_gen == 0 {
            sc.visited.raw.fill(0);
            sc.visit_gen = 1;
        }
        let vgen = sc.visit_gen;
        sc.stack.clear();
        sc.stack.push((entry, 0));
        sc.visited[entry] = vgen;
        while let Some((block, next)) = sc.stack.pop() {
            let s = sc.succ_start[block] as usize;
            let e = sc.succ_end[block] as usize;
            if (next as usize) < e - s {
                sc.stack.push((block, next + 1));
                let succ = sc.succ_list[s + next as usize];
                if sc.visited[succ] != vgen {
                    sc.visited[succ] = vgen;
                    sc.stack.push((succ, 0));
                }
            } else {
                out.push(block);
            }
        }
        out.reverse();
    });
}

pub fn borrow_cfg(body: &Body) -> PooledCfg {
    let mut cfg = CFG_POOL.with(|pool| pool.borrow_mut().pop()).unwrap_or_else(Cfg::empty);
    if !cfg.matches(body) {
        cfg.rebuild(body);
    }
    PooledCfg { cfg: Some(cfg) }
}

impl Cfg {
    fn empty() -> Cfg {
        Cfg {
            rpo: Vec::new(),
            order: IndexVec::new(),
            pred_start: Vec::new(),
            pred_list: Vec::new(),
            edges_in: IndexVec::new(),
            idom: IndexVec::new(),
            child_start: Vec::new(),
            child_list: Vec::new(),
            cached_block_count: usize::MAX,
            cached_entry: Block(NONE),
            cached_layout: Vec::new(),
            cached_succ_end: Vec::new(),
            cached_raw_succs: Vec::new(),
        }
    }

    #[allow(dead_code)]
    pub fn new(body: &Body) -> Cfg {
        let mut cfg = Cfg::empty();
        cfg.rebuild(body);
        cfg
    }

    fn matches(&self, body: &Body) -> bool {
        if self.cached_block_count != body.blocks.len()
            || self.cached_entry != body.entry()
            || self.cached_layout != body.layout
            || self.cached_succ_end.len() != body.layout.len()
        {
            return false;
        }
        let mut start = 0usize;
        for (idx, &block) in body.layout.iter().enumerate() {
            let end = self.cached_succ_end[idx] as usize;
            let mut pos = start;
            let mut ok = true;
            for_each_successor_block(body, block, |succ| {
                if pos < end && self.cached_raw_succs[pos] == succ {
                    pos += 1;
                } else {
                    ok = false;
                }
            });
            if !ok || pos != end {
                return false;
            }
            start = end;
        }
        true
    }

    pub fn rebuild(&mut self, body: &Body) {
        let count = body.blocks.len();
        let entry = body.entry();
        self.cached_block_count = count;
        self.cached_entry = entry;
        self.cached_layout.clear();
        self.cached_layout.extend_from_slice(&body.layout);
        self.cached_succ_end.clear();
        self.cached_raw_succs.clear();
        if body.layout.len() == 1 {
            let mut has_succ = false;
            for_each_successor_block(body, entry, |_| has_succ = true);
            if !has_succ {
                self.cached_succ_end.push(0);
                self.rpo.clear();
                self.rpo.push(entry);
                self.order.clear();
                self.order.resize(count, NONE);
                self.order[entry] = 0;
                self.edges_in.clear();
                self.edges_in.resize(count, 0);
                self.pred_start.clear();
                self.pred_start.resize(count + 1, 0);
                self.pred_list.clear();
                self.idom.clear();
                self.idom.resize(count, NO_BLOCK);
                self.idom[entry] = entry;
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
            sc.raw_start.clear();
            sc.raw_start.resize(count, 0);
            sc.raw_end.clear();
            sc.raw_end.resize(count, 0);
            if sc.seen_succ.len() < count {
                sc.seen_succ.resize(count, 0);
            }
            for &b in &body.layout {
                sc.succ_start[b] = sc.succ_list.len() as u32;
                sc.raw_start[b.index()] = self.cached_raw_succs.len() as u32;
                sc.seen_gen = sc.seen_gen.wrapping_add(1);
                if sc.seen_gen == 0 {
                    sc.seen_succ.raw.fill(0);
                    sc.seen_gen = 1;
                }
                let stamp = sc.seen_gen;
                for_each_successor_block(body, b, |succ| {
                    self.cached_raw_succs.push(succ);
                    if sc.seen_succ[succ] != stamp {
                        sc.seen_succ[succ] = stamp;
                        sc.succ_list.push(succ);
                    }
                });
                sc.succ_end[b] = sc.succ_list.len() as u32;
                let raw_end = self.cached_raw_succs.len() as u32;
                sc.raw_end[b.index()] = raw_end;
                self.cached_succ_end.push(raw_end);
            }
            if sc.visited.len() < count {
                sc.visited.resize(count, 0);
            }
            sc.visit_gen = sc.visit_gen.wrapping_add(1);
            if sc.visit_gen == 0 {
                sc.visited.raw.fill(0);
                sc.visit_gen = 1;
            }
            let vgen = sc.visit_gen;
            self.rpo.clear();
            sc.stack.clear();
            sc.stack.push((entry, 0));
            sc.visited[entry] = vgen;
            while let Some((block, next)) = sc.stack.pop() {
                let s = sc.succ_start[block] as usize;
                let e = sc.succ_end[block] as usize;
                let len = e - s;
                if (next as usize) < len {
                    sc.stack.push((block, next + 1));
                    let succ = sc.succ_list[s + next as usize];
                    if sc.visited[succ] != vgen {
                        sc.visited[succ] = vgen;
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
                self.order[*block] = index as u32;
            }
            self.edges_in.clear();
            self.edges_in.resize(count, 0);
            sc.counts.clear();
            sc.counts.resize(count + 1, 0);
            for &block in &self.rpo {
                let s = sc.succ_start[block] as usize;
                let e = sc.succ_end[block] as usize;
                for idx in s..e {
                    let succ = sc.succ_list[idx];
                    sc.counts[succ.index()] += 1;
                }
                let rs = sc.raw_start[block.index()] as usize;
                let re = sc.raw_end[block.index()] as usize;
                for &succ in &self.cached_raw_succs[rs..re] {
                    self.edges_in[succ] += 1;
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
                let s = sc.succ_start[block] as usize;
                let e = sc.succ_end[block] as usize;
                for idx in s..e {
                    let succ = sc.succ_list[idx];
                    let pos = sc.fill[succ.index()] as usize;
                    self.pred_list[pos] = block;
                    sc.fill[succ.index()] += 1;
                }
            }
            self.idom.clear();
            self.idom.resize(count, NO_BLOCK);
            self.idom[entry] = entry;
            let mut changed = true;
            while changed {
                changed = false;
                for &block in self.rpo.iter().skip(1) {
                    let mut new_idom = NO_BLOCK;
                    let ps = self.pred_start[block.index()] as usize;
                    let pe = self.pred_start[block.index() + 1] as usize;
                    for &pred in &self.pred_list[ps..pe] {
                        if self.idom[pred] == NO_BLOCK {
                            continue;
                        }
                        new_idom = if new_idom == NO_BLOCK {
                            pred
                        } else {
                            intersect(&self.idom, &self.order, pred, new_idom)
                        };
                    }
                    if new_idom != NO_BLOCK && self.idom[block] != new_idom {
                        self.idom[block] = new_idom;
                        changed = true;
                    }
                }
            }
            sc.counts.clear();
            sc.counts.resize(count + 1, 0);
            for &block in self.rpo.iter().skip(1) {
                sc.counts[self.idom[block].index()] += 1;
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
                let parent = self.idom[block].index();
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
        self.order[block] != NONE
    }

    pub fn dominates(&self, a: Block, b: Block) -> bool {
        if !self.reachable(a) || !self.reachable(b) {
            return false;
        }
        let mut current = b;
        loop {
            if current == a {
                return true;
            }
            let up = self.idom[current];
            if up == current {
                return false;
            }
            if self.order[up] < self.order[a] {
                return false;
            }
            current = up;
        }
    }

    pub fn idom_of(&self, block: Block) -> Option<Block> {
        let up = self.idom[block];
        if up == NO_BLOCK || up == block { None } else { Some(up) }
    }

    pub fn lca(&self, a: Block, b: Block) -> Block {
        intersect(&self.idom, &self.order, a, b)
    }

    pub fn frontiers(&self) -> PooledFrontiers {
        let mut frontiers = FRONTIERS_POOL.with(|pool| pool.borrow_mut().pop()).unwrap_or_else(Frontiers::empty);
        let n = self.order.len();
        FRONTIER_BUILD.with(|cell| {
            let mut sc = cell.borrow_mut();
            sc.last_block.clear();
            sc.last_block.resize(n, NO_BLOCK);
            sc.counts.clear();
            sc.counts.resize(n, 0);
            sc.pairs.clear();
            for &block in &self.rpo {
                let preds = self.preds(block);
                if preds.len() < 2 {
                    continue;
                }
                let stop = self.idom[block];
                for &pred in preds {
                    let mut runner = pred;
                    while runner != stop && runner != NO_BLOCK {
                        if sc.last_block[runner] != block {
                            sc.last_block[runner] = block;
                            sc.counts[runner] += 1;
                            sc.pairs.push((runner, block));
                        }
                        let up = self.idom[runner];
                        if up == runner {
                            break;
                        }
                        runner = up;
                    }
                }
            }
            frontiers.start.clear();
            frontiers.start.resize(n + 1, 0);
            for (i, &count) in sc.counts.iter().enumerate() {
                frontiers.start[i + 1] = frontiers.start[i] + count;
            }
            sc.fill.clear();
            sc.fill.raw.extend_from_slice(&frontiers.start);
            frontiers.list.clear();
            frontiers.list.resize(frontiers.start[n] as usize, Block(0));
            let FrontierBuildScratch { pairs, fill, .. } = &mut *sc;
            for &(runner, block) in pairs.iter() {
                let pos = fill[runner] as usize;
                frontiers.list[pos] = block;
                fill[runner] += 1;
            }
        });
        PooledFrontiers {
            frontiers: Some(frontiers),
        }
    }
}

fn intersect(idom: &IndexSlice<Block, Block>, order: &IndexSlice<Block, u32>, mut a: Block, mut b: Block) -> Block {
    while a != b {
        while order[a] > order[b] {
            a = idom[a];
        }
        while order[b] > order[a] {
            b = idom[b];
        }
    }
    a
}
