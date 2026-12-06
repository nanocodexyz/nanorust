use nanorust_ir::{
    Block, BlockCallData, Body, Inst, InstData, JumpTableData, StackSlot, StackSlotData, Value, ValueData, ValueDef, ValueList,
};

pub fn run(body: &mut Body) -> bool {
    let old = std::mem::take(body);
    let mut values: Vec<Value> = vec![Value(u32::MAX); old.values.len()];
    let mut blocks: Vec<Block> = vec![Block(u32::MAX); old.blocks.len()];
    let mut slots: Vec<StackSlot> = vec![StackSlot(u32::MAX); old.slots.len()];
    let mut out = Body::default();
    for (index, block) in old.layout.iter().enumerate() {
        blocks[block.index()] = Block::new(index);
        out.blocks.push(nanorust_ir::BlockData {
            params: Vec::new(),
            insts: Vec::new(),
            cold: old.blocks[block.index()].cold,
            catch: old.blocks[block.index()].catch,
        });
        out.layout.push(Block::new(index));
    }
    let mut inst_count: usize = 0;
    for block in &old.layout {
        let new_block = blocks[block.index()];
        for (index, param) in old.blocks[block.index()].params.iter().enumerate() {
            let value = Value::new(out.values.len());
            out.values.push(ValueData {
                ty: old.values[param.index()].ty,
                def: ValueDef::Param(new_block, index as u32),
            });
            values[param.index()] = value;
            out.blocks[new_block.index()].params.push(value);
        }
        for inst in &old.blocks[block.index()].insts {
            let new_inst = Inst::new(inst_count);
            inst_count += 1;
            for (index, result) in old.inst_results(*inst).iter().enumerate() {
                let value = Value::new(out.values.len());
                out.values.push(ValueData {
                    ty: old.values[result.index()].ty,
                    def: ValueDef::Result(new_inst, index as u32),
                });
                values[result.index()] = value;
            }
            if let InstData::StackAddr { slot, .. } = old.insts[inst.index()]
                && slots[slot.index()].0 == u32::MAX
            {
                slots[slot.index()] = StackSlot::new(out.slots.len());
                let data = old.slots[slot.index()];
                out.slots.push(StackSlotData {
                    size: data.size,
                    align: data.align,
                });
            }
        }
    }
    let map = |value: Value| -> Value {
        let mapped = values[value.index()];
        assert!(mapped.0 != u32::MAX, "compaction of an undefined value");
        mapped
    };
    for block in &old.layout {
        let new_block = blocks[block.index()];
        for inst in &old.blocks[block.index()].insts {
            let mut data = old.insts[inst.index()];
            Body::map_direct_args(&mut data, map);
            let list = |out: &mut Body, list: ValueList| -> ValueList {
                let mapped: Vec<Value> = old.list(list).iter().map(|value| map(*value)).collect();
                out.make_list(&mapped)
            };
            let call = |out: &mut Body, call: nanorust_ir::BlockCall| -> nanorust_ir::BlockCall {
                let data: BlockCallData = old.block_call(call);
                let args: Vec<Value> = old.list(data.args).iter().map(|value| map(*value)).collect();
                out.make_block_call(blocks[data.block.index()], &args)
            };
            data = match data {
                InstData::StackAddr { slot, offset } => InstData::StackAddr {
                    slot: slots[slot.index()],
                    offset,
                },
                InstData::Call { callee, args } => InstData::Call {
                    callee,
                    args: list(&mut out, args),
                },
                InstData::Return { args } => InstData::Return {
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
                    let table_data: JumpTableData = old.jump_tables[table.index()].clone();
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
            let results: Vec<Value> = old.inst_results(*inst).iter().map(|value| map(*value)).collect();
            let results = out.make_list(&results);
            let new_inst = Inst::new(out.insts.len());
            out.insts.push(data);
            out.results.push(results);
            out.blocks[new_block.index()].insts.push(new_inst);
        }
    }
    out.shuffles = old.shuffles.clone();
    let changed = out.values.len() != old.values.len() || out.insts.len() != old.insts.len() || out.slots.len() != old.slots.len();
    *body = out;
    changed
}
