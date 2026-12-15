use nanorust_index::DenseBitSet;
use nanorust_ir::{Block, BlockCallData, Body, IndexVec, Inst, InstData, StackSlot, StackSlotData, Value, ValueData, ValueDef, ValueList};
use std::cell::RefCell;

struct CompactScratch {
    slot_used: DenseBitSet<StackSlot>,
    values: IndexVec<Value, Value>,
    blocks: IndexVec<Block, Block>,
    slots: IndexVec<StackSlot, StackSlot>,
}

impl CompactScratch {
    fn new() -> Self {
        Self {
            slot_used: DenseBitSet::new(),
            values: IndexVec::new(),
            blocks: IndexVec::new(),
            slots: IndexVec::new(),
        }
    }
}

thread_local! {
    static COMPACT_SCRATCH: RefCell<CompactScratch> = RefCell::new(CompactScratch::new());
}

pub fn run(body: &mut Body) -> bool {
    COMPACT_SCRATCH.with(|cell| {
        let mut sc = cell.borrow_mut();
        if body.layout.len() == body.blocks.len() {
            let mut placed = 0usize;
            sc.slot_used.clear_to(body.slots.len());
            let mut used_slots = 0usize;
            for block in &body.layout {
                let insts = &body.blocks[*block].insts;
                placed += insts.len();
                if used_slots < body.slots.len() {
                    for &inst in insts {
                        if let InstData::StackAddr { slot, .. } = body.insts[inst]
                            && sc.slot_used.insert(slot)
                        {
                            used_slots += 1;
                        }
                    }
                }
            }
            if placed == body.insts.len() && used_slots == body.slots.len() {
                return false;
            }
        }
        let old = std::mem::take(body);
        sc.values.clear();
        sc.values.resize(old.values.len(), Value(u32::MAX));
        sc.blocks.clear();
        sc.blocks.resize(old.blocks.len(), Block(u32::MAX));
        sc.slots.clear();
        sc.slots.resize(old.slots.len(), StackSlot(u32::MAX));
        let mut out = Body {
            values: IndexVec::with_capacity(old.values.len()),
            insts: IndexVec::with_capacity(old.insts.len()),
            results: IndexVec::with_capacity(old.results.len()),
            blocks: IndexVec::with_capacity(old.layout.len()),
            layout: Vec::with_capacity(old.layout.len()),
            pool: Vec::with_capacity(old.pool.len()),
            block_calls: IndexVec::with_capacity(old.block_calls.len()),
            ..Body::default()
        };
        for block in &old.layout {
            let bdata = &old.blocks[*block];
            let new_block = out.blocks.push(nanorust_ir::BlockData {
                params: Vec::with_capacity(bdata.params.len()),
                insts: Vec::with_capacity(bdata.insts.len()),
                cold: bdata.cold,
                catch: bdata.catch,
            });
            sc.blocks[*block] = new_block;
            out.layout.push(new_block);
        }
        let mut inst_count: usize = 0;
        for block in &old.layout {
            let new_block = sc.blocks[*block];
            for (index, param) in old.blocks[*block].params.iter().enumerate() {
                let value = out.values.push(ValueData {
                    ty: old.values[*param].ty,
                    def: ValueDef::Param(new_block, index as u32),
                });
                sc.values[*param] = value;
                out.blocks[new_block].params.push(value);
            }
            for inst in &old.blocks[*block].insts {
                let new_inst = Inst::new(inst_count);
                inst_count += 1;
                for (index, result) in old.inst_results(*inst).iter().enumerate() {
                    let value = out.values.push(ValueData {
                        ty: old.values[*result].ty,
                        def: ValueDef::Result(new_inst, index as u32),
                    });
                    sc.values[*result] = value;
                }
                if let InstData::StackAddr { slot, .. } = old.insts[*inst]
                    && sc.slots[slot].0 == u32::MAX
                {
                    let data = old.slots[slot];
                    sc.slots[slot] = out.slots.push(StackSlotData {
                        size: data.size,
                        align: data.align,
                    });
                }
            }
        }
        let values = &sc.values;
        let blocks = &sc.blocks;
        let slots = &sc.slots;
        let map = |value: Value| -> Value {
            let mut v = value;
            for _ in 0..old.values.len() {
                let mapped = values[v];
                if mapped.0 != u32::MAX {
                    return mapped;
                }
                if let ValueDef::Alias(target) = old.values[v].def {
                    v = target;
                } else {
                    break;
                }
            }
            panic!("compaction of an undefined value");
        };
        for block in &old.layout {
            let new_block = blocks[*block];
            for inst in &old.blocks[*block].insts {
                let mut data = old.insts[*inst];
                Body::map_direct_args(&mut data, map);
                let list = |out: &mut Body, list: ValueList| -> ValueList { mapped_list(out, old.list(list), map) };
                let call = |out: &mut Body, call: nanorust_ir::BlockCall| -> nanorust_ir::BlockCall {
                    let data: BlockCallData = old.block_call(call);
                    let args = mapped_list(out, old.list(data.args), map);
                    out.block_calls.push(BlockCallData {
                        block: blocks[data.block],
                        args,
                    })
                };
                data = match data {
                    InstData::StackAddr { slot, offset } => InstData::StackAddr { slot: slots[slot], offset },
                    InstData::Call { callee, args } => InstData::Call {
                        callee,
                        args: list(&mut out, args),
                    },
                    InstData::TailCall { callee, args } => InstData::TailCall {
                        callee,
                        args: list(&mut out, args),
                    },
                    InstData::Return { args } => InstData::Return {
                        args: list(&mut out, args),
                    },
                    InstData::Arm { op, args } => InstData::Arm {
                        op,
                        args: list(&mut out, args),
                    },
                    InstData::Kernel { kernel, args } => InstData::Kernel {
                        kernel,
                        args: list(&mut out, args),
                    },
                    InstData::X86 { op, imm, args } => InstData::X86 {
                        op,
                        imm,
                        args: list(&mut out, args),
                    },
                    InstData::Invoke {
                        callee,
                        args,
                        normal,
                        cleanup,
                    } => {
                        let args = list(&mut out, args);
                        let normal = call(&mut out, normal);
                        let cleanup = call(&mut out, cleanup);
                        InstData::Invoke {
                            callee,
                            args,
                            normal,
                            cleanup,
                        }
                    }
                    InstData::Jump { dest } => InstData::Jump {
                        dest: call(&mut out, dest),
                    },
                    InstData::Brif {
                        cond,
                        then_dest,
                        else_dest,
                    } => {
                        let then_dest = call(&mut out, then_dest);
                        let else_dest = call(&mut out, else_dest);
                        InstData::Brif {
                            cond,
                            then_dest,
                            else_dest,
                        }
                    }
                    InstData::Switch { arg, table } => {
                        let table_data = &old.jump_tables[table];
                        let cases = table_data
                            .cases
                            .iter()
                            .map(|(key, target)| (*key, call(&mut out, *target)))
                            .collect();
                        let default = call(&mut out, table_data.default);
                        InstData::Switch {
                            arg,
                            table: out.make_jump_table(cases, default),
                        }
                    }
                    other => other,
                };
                let results = mapped_list(&mut out, old.inst_results(*inst), map);
                let new_inst = out.insts.push(data);
                out.results.push(results);
                out.blocks[new_block].insts.push(new_inst);
            }
        }
        out.shuffles = old.shuffles;
        let changed = out.values.len() != old.values.len() || out.insts.len() != old.insts.len() || out.slots.len() != old.slots.len();
        *body = out;
        changed
    })
}

fn mapped_list(out: &mut Body, values: &[Value], map: impl Fn(Value) -> Value) -> ValueList {
    if values.is_empty() {
        return ValueList::EMPTY;
    }
    let start = out.pool.len();
    assert!(start + values.len() < u32::MAX as usize, "value pool overflow");
    out.pool.extend(values.iter().map(|value| map(*value)));
    ValueList {
        start: start as u32,
        len: values.len() as u32,
    }
}
