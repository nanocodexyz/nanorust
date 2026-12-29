use crate::cfg::{Cfg, NO_BLOCK};
use crate::util::{def_data, iconst_of, set_call};
use nanorust_index::{IndexSlice, IndexVec};
use nanorust_ir::{BinaryOp, Block, Body, CastOp, Inst, InstData, IntCC, Lanes, MemFlags, Type, Value, ValueDef};
use nanorust_sim_core::{Canary, armed};

pub const VECTOR_BYTES: u32 = 16;
pub const LOOPS_MAX: usize = 16;

struct Fill {
    header: Block,
    entry_call: nanorust_ir::BlockCall,
    exit_call: nanorust_ir::BlockCall,
    pre: Block,
    bound: Value,
    bound_const: Option<u128>,
    base: Value,
    value: Value,
    stride: u32,
    offset: i32,
    single_exit: Option<Block>,
}

pub fn run(body: &mut Body) -> bool {
    let cfg = crate::cfg::borrow_cfg(body);
    let mut inst_block = IndexVec::from_elem_n(NO_BLOCK, body.insts.len());
    for &block in &cfg.rpo {
        for &inst in &body.blocks[block].insts {
            inst_block[inst] = block;
        }
    }
    let mut fills: Vec<Fill> = Vec::new();
    for header in &cfg.rpo {
        if fills.len() >= LOOPS_MAX {
            break;
        }
        if let Some(fill) = find(body, &cfg, &inst_block, *header).or_else(|| find_single(body, &cfg, &inst_block, *header)) {
            fills.push(fill);
        }
    }
    for fill in &fills {
        apply(body, fill);
    }
    !fills.is_empty()
}

fn outside(cfg_blocks: &[Block], body: &Body, inst_block: &IndexSlice<Inst, Block>, value: Value) -> bool {
    let block = match body.values[value].def {
        ValueDef::Param(block, _) => block,
        ValueDef::Result(inst, _) => {
            let b = inst_block.get(inst).copied().unwrap_or(NO_BLOCK);
            if b == NO_BLOCK {
                return false;
            }
            b
        }
        _ => return false,
    };
    !cfg_blocks.contains(&block)
}

fn find(body: &Body, cfg: &Cfg, inst_block: &IndexSlice<Inst, Block>, header: Block) -> Option<Fill> {
    let preds = cfg.preds(header);
    if preds.len() != 2 || body.blocks[header].params.len() != 1 || body.blocks[header].catch {
        return None;
    }
    let latch = *preds.iter().find(|pred| cfg.dominates(header, **pred))?;
    let pre = *preds.iter().find(|pred| **pred != latch)?;
    if latch == header || cfg.preds(latch) != [header] || cfg.edges_in[header] != 2 {
        return None;
    }
    let iv = body.blocks[header].params[0];
    let header_insts = &body.blocks[header].insts;
    if header_insts.len() != 2 {
        return None;
    }
    let InstData::Icmp { cond, args } = body.insts[header_insts[0]] else {
        return None;
    };
    let InstData::Brif {
        cond: test,
        then_dest,
        else_dest,
    } = body.insts[header_insts[1]]
    else {
        return None;
    };
    if test != body.inst_results(header_insts[0])[0] {
        return None;
    }
    let (enter_cond, exit_call) = if body.block_call(then_dest).block == latch && body.block_call_args(then_dest).is_empty() {
        (cond, else_dest)
    } else if body.block_call(else_dest).block == latch && body.block_call_args(else_dest).is_empty() {
        (crate::fold::invert_cond(cond), then_dest)
    } else {
        return None;
    };
    let exit_block = body.block_call(exit_call).block;
    if exit_block == latch || exit_block == header {
        return None;
    }
    let bound = match (enter_cond, args) {
        (IntCC::Ult, [a, b]) if a == iv => b,
        (IntCC::Ugt, [a, b]) if b == iv => a,
        _ => return None,
    };
    let blocks = [header, latch];
    if body.value_type(iv) != Type::I64 {
        return None;
    }
    let bound_const = if outside(&blocks, body, inst_block, bound) {
        None
    } else {
        Some(iconst_of(body, bound)?)
    };
    let mut store: Option<(Value, Value)> = None;
    let mut store_offset: i32 = 0;
    let mut next: Option<Value> = None;
    let latch_insts = &body.blocks[latch].insts;
    let (term, rest) = latch_insts.split_last()?;
    let InstData::Jump { dest } = body.insts[*term] else {
        return None;
    };
    if body.block_call(dest).block != header {
        return None;
    }
    for inst in rest {
        match body.insts[*inst] {
            InstData::Store { offset, args, flags } if !flags.volatile && store.is_none() => {
                store = Some((args[0], args[1]));
                store_offset = offset;
            }
            InstData::Binary {
                op: BinaryOp::Iadd,
                args: [a, b],
            } if (a == iv && iconst_of(body, b) == Some(1)) || (b == iv && iconst_of(body, a) == Some(1)) => {
                next = Some(body.inst_results(*inst)[0]);
            }
            InstData::Binary { .. } | InstData::Cast { .. } | InstData::Iconst { .. } => {}
            _ => return None,
        }
    }
    let (value, addr) = store?;
    let next = next?;
    if body.block_call_args(dest) != [next] {
        return None;
    }
    let ty = body.value_type(value);
    let stride = ty.bytes();
    if !ty.is_int()
        || ty == Type::Ptr
        || !matches!(stride, 1 | 2 | 4 | 8)
        || (!outside(&blocks, body, inst_block, value) && iconst_of(body, value).is_none())
    {
        return None;
    }
    let (base, scaled) = match def_data(body, addr)? {
        InstData::Binary {
            op: BinaryOp::Iadd,
            args: [a, b],
        } if outside(&blocks, body, inst_block, a) => (a, b),
        InstData::Binary {
            op: BinaryOp::Iadd,
            args: [a, b],
        } if outside(&blocks, body, inst_block, b) => (b, a),
        _ => return None,
    };
    let scaled_unwrapped = match def_data(body, scaled) {
        Some(InstData::Cast {
            op: CastOp::Bitcast, arg, ..
        }) => arg,
        _ => scaled,
    };
    let (index, scale) = match def_data(body, scaled_unwrapped) {
        Some(InstData::Binary {
            op: BinaryOp::Ishl,
            args: [x, k],
        }) => (x, 1u128.checked_shl(u32::try_from(iconst_of(body, k)?).ok()?)?),
        Some(InstData::Binary {
            op: BinaryOp::Imul,
            args: [x, k],
        }) => (x, iconst_of(body, k)?),
        _ => (scaled_unwrapped, 1),
    };
    if scale != u128::from(stride) {
        return None;
    }
    let index = match def_data(body, index) {
        Some(InstData::Cast {
            op: CastOp::Bitcast, arg, ..
        }) => arg,
        _ => index,
    };
    if index != iv {
        return None;
    }
    for inst in rest {
        let mut escapes = false;
        for result in body.inst_results(*inst) {
            escapes |= used_outside(body, &blocks, *result);
        }
        if escapes {
            return None;
        }
    }
    let entry_call = entry_call(body, pre, header)?;
    if !body
        .block_call_args(exit_call)
        .iter()
        .all(|&arg| outside(&blocks, body, inst_block, arg))
    {
        return None;
    }
    Some(Fill {
        header,
        entry_call,
        exit_call,
        pre,
        bound,
        bound_const,
        base,
        value,
        stride,
        offset: store_offset,
        single_exit: None,
    })
}

fn find_single(body: &Body, cfg: &Cfg, inst_block: &IndexSlice<Inst, Block>, header: Block) -> Option<Fill> {
    let preds = cfg.preds(header);
    if preds.len() != 2 || body.blocks[header].params.len() != 1 || body.blocks[header].catch {
        return None;
    }
    if !preds.contains(&header) || cfg.edges_in[header] != 2 {
        return None;
    }
    let pre = *preds.iter().find(|&&pred| pred != header)?;
    let iv = body.blocks[header].params[0];
    if body.value_type(iv) != Type::I64 {
        return None;
    }
    let header_insts = &body.blocks[header].insts;
    let (term, rest) = header_insts.split_last()?;
    let InstData::Brif {
        cond: test,
        then_dest,
        else_dest,
    } = body.insts[*term]
    else {
        return None;
    };
    let (back_dest, exit_dest, back_is_then) = match (
        body.block_call(then_dest).block == header,
        body.block_call(else_dest).block == header,
    ) {
        (true, false) => (then_dest, else_dest, true),
        (false, true) => (else_dest, then_dest, false),
        _ => return None,
    };
    let exit_block = body.block_call(exit_dest).block;
    if exit_block == header || !body.block_call_args(exit_dest).is_empty() {
        return None;
    }
    let blocks = [header];
    let mut store: Option<(Value, Value, i32)> = None;
    let mut next: Option<Value> = None;
    let mut cmp_inst: Option<(IntCC, [Value; 2])> = None;
    for &inst in rest {
        match body.insts[inst] {
            InstData::Store { offset, args, flags } if !flags.volatile && store.is_none() => {
                store = Some((args[0], args[1], offset));
            }
            InstData::Binary {
                op: BinaryOp::Iadd,
                args: [a, b],
            } if (a == iv && iconst_of(body, b) == Some(1)) || (b == iv && iconst_of(body, a) == Some(1)) => {
                next = Some(body.inst_results(inst)[0]);
            }
            InstData::Icmp { cond, args } if body.inst_results(inst)[0] == test => {
                let c = if back_is_then { cond } else { crate::fold::invert_cond(cond) };
                cmp_inst = Some((c, args));
            }
            InstData::Binary { .. } | InstData::Cast { .. } | InstData::Iconst { .. } => {}
            _ => return None,
        }
    }
    let (value, addr, store_offset) = store?;
    let next = next?;
    let (cond, args) = cmp_inst?;
    if body.block_call_args(back_dest) != [next] {
        return None;
    }
    let (bound, bound_const) = match (cond, args) {
        (IntCC::Ult | IntCC::Ne, [a, b]) if a == next => (b, None),
        (IntCC::Ugt | IntCC::Ne, [a, b]) if b == next => (a, None),
        (IntCC::Ne, [a, b]) if a == iv => {
            let last = iconst_of(body, b)?;
            if last >= u128::from(u64::MAX) {
                return None;
            }
            (b, Some(last + 1))
        }
        (IntCC::Ne, [a, b]) if b == iv => {
            let last = iconst_of(body, a)?;
            if last >= u128::from(u64::MAX) {
                return None;
            }
            (a, Some(last + 1))
        }
        _ => return None,
    };
    let bound_const = if bound_const.is_some() {
        bound_const
    } else if outside(&blocks, body, inst_block, bound) {
        None
    } else {
        Some(iconst_of(body, bound)?)
    };
    let ty = body.value_type(value);
    let stride = ty.bytes();
    if !ty.is_int()
        || ty == Type::Ptr
        || !matches!(stride, 1 | 2 | 4 | 8)
        || (!outside(&blocks, body, inst_block, value) && iconst_of(body, value).is_none())
    {
        return None;
    }
    let (base, scaled) = match def_data(body, addr)? {
        InstData::Binary {
            op: BinaryOp::Iadd,
            args: [a, b],
        } if outside(&blocks, body, inst_block, a) => (a, b),
        InstData::Binary {
            op: BinaryOp::Iadd,
            args: [a, b],
        } if outside(&blocks, body, inst_block, b) => (b, a),
        _ => return None,
    };
    let scaled_unwrapped = match def_data(body, scaled) {
        Some(InstData::Cast {
            op: CastOp::Bitcast, arg, ..
        }) => arg,
        _ => scaled,
    };
    let (index, scale) = match def_data(body, scaled_unwrapped) {
        Some(InstData::Binary {
            op: BinaryOp::Ishl,
            args: [x, k],
        }) => (x, 1u128.checked_shl(u32::try_from(iconst_of(body, k)?).ok()?)?),
        Some(InstData::Binary {
            op: BinaryOp::Imul,
            args: [x, k],
        }) => (x, iconst_of(body, k)?),
        _ => (scaled_unwrapped, 1),
    };
    if scale != u128::from(stride) {
        return None;
    }
    let index = match def_data(body, index) {
        Some(InstData::Cast {
            op: CastOp::Bitcast, arg, ..
        }) => arg,
        _ => index,
    };
    if index != iv {
        return None;
    }
    for &inst in rest {
        for &result in body.inst_results(inst) {
            if used_outside(body, &blocks, result) {
                return None;
            }
        }
    }
    let entry_call = entry_call(body, pre, header)?;
    Some(Fill {
        header,
        entry_call,
        exit_call: exit_dest,
        pre,
        bound,
        bound_const,
        base,
        value,
        stride,
        offset: store_offset,
        single_exit: Some(exit_block),
    })
}

fn used_outside(body: &Body, blocks: &[Block], value: Value) -> bool {
    for block in &body.layout {
        if blocks.contains(block) {
            continue;
        }
        for inst in &body.blocks[*block].insts {
            let mut used = false;
            body.for_each_arg(*inst, |arg| used |= arg == value);
            if body.insts[*inst].is_terminator() {
                crate::cfg::for_each_successor(body, *inst, |call| used |= body.block_call_args(call).contains(&value));
            }
            if used {
                return true;
            }
        }
    }
    false
}

fn entry_call(body: &Body, pre: Block, header: Block) -> Option<nanorust_ir::BlockCall> {
    let term = body.terminator(pre)?;
    let mut found: Option<nanorust_ir::BlockCall> = None;
    let mut count = 0;
    crate::cfg::for_each_successor(body, term, |call| {
        if body.block_calls[call].block == header {
            found = Some(call);
            count += 1;
        }
    });
    if count != 1 || matches!(body.insts[term], InstData::Invoke { .. }) {
        return None;
    }
    found
}

fn value_of(body: &mut Body, block: Block, data: InstData, ty: Type) -> Value {
    let inst = body.append_inst(block, data, &[ty]);
    body.inst_results(inst)[0]
}

fn uniform_fill_byte(body: &Body, value: Value, stride: u32) -> Option<u8> {
    let imm = iconst_of(body, value)?;
    let byte = (imm & 0xff) as u8;
    for i in 1..stride {
        if ((imm >> (i * 8)) & 0xff) as u8 != byte {
            return None;
        }
    }
    Some(byte)
}

fn apply_memset(body: &mut Body, fill: &Fill, fill_byte: Option<u8>) {
    let shift = fill.stride.trailing_zeros();
    let term = body.blocks[fill.pre].insts.pop().expect("preheader terminator");
    let bound = if let Some(imm) = fill.bound_const {
        value_of(body, fill.pre, InstData::Iconst { ty: Type::I64, imm }, Type::I64)
    } else {
        fill.bound
    };
    body.blocks[fill.pre].insts.push(term);
    let exit_block = body.block_call(fill.exit_call).block;
    let exit_args = body.block_call_args(fill.exit_call).to_vec();
    let guard = body.make_block();
    let do_set = body.make_block();
    let index = body.append_block_param(guard, Type::I64);
    let start = body.block_call_args(fill.entry_call).to_vec();
    set_call(body, fill.entry_call, guard, &start);
    let below = value_of(
        body,
        guard,
        InstData::Icmp {
            cond: IntCC::Ult,
            args: [index, bound],
        },
        Type::I8,
    );
    let cond = if shift > 0 {
        let max_elems = value_of(
            body,
            guard,
            InstData::Iconst {
                ty: Type::I64,
                imm: u128::from(u64::MAX >> shift),
            },
            Type::I64,
        );
        let safe_bound = value_of(
            body,
            guard,
            InstData::Icmp {
                cond: IntCC::Ule,
                args: [bound, max_elems],
            },
            Type::I8,
        );
        value_of(
            body,
            guard,
            InstData::Binary {
                op: BinaryOp::Band,
                args: [below, safe_bound],
            },
            Type::I8,
        )
    } else {
        below
    };
    let to_set = body.make_block_call(do_set, &[]);
    let to_skip = if shift > 0 || fill.single_exit.is_some() {
        body.make_block_call(fill.header, &[index])
    } else {
        body.make_block_call(exit_block, &exit_args)
    };
    body.append_inst(
        guard,
        InstData::Brif {
            cond,
            then_dest: to_set,
            else_dest: to_skip,
        },
        &[],
    );
    let raw_elems = value_of(
        body,
        do_set,
        InstData::Binary {
            op: BinaryOp::Isub,
            args: [bound, index],
        },
        Type::I64,
    );
    let raw_len = if shift > 0 {
        let sh = value_of(
            body,
            do_set,
            InstData::Iconst {
                ty: Type::I64,
                imm: u128::from(shift),
            },
            Type::I64,
        );
        value_of(
            body,
            do_set,
            InstData::Binary {
                op: BinaryOp::Ishl,
                args: [raw_elems, sh],
            },
            Type::I64,
        )
    } else {
        raw_elems
    };
    let len = if armed(Canary::OptFill) {
        let one = value_of(body, do_set, InstData::Iconst { ty: Type::I64, imm: 1 }, Type::I64);
        value_of(
            body,
            do_set,
            InstData::Binary {
                op: BinaryOp::Isub,
                args: [raw_len, one],
            },
            Type::I64,
        )
    } else {
        raw_len
    };
    let idx_bytes = if shift > 0 {
        let sh = value_of(
            body,
            do_set,
            InstData::Iconst {
                ty: Type::I64,
                imm: u128::from(shift),
            },
            Type::I64,
        );
        value_of(
            body,
            do_set,
            InstData::Binary {
                op: BinaryOp::Ishl,
                args: [index, sh],
            },
            Type::I64,
        )
    } else {
        index
    };
    let idx_ptr = value_of(
        body,
        do_set,
        InstData::Cast {
            op: CastOp::Bitcast,
            to: Type::Ptr,
            arg: idx_bytes,
        },
        Type::Ptr,
    );
    let base_ptr = value_of(
        body,
        do_set,
        InstData::Binary {
            op: BinaryOp::Iadd,
            args: [fill.base, idx_ptr],
        },
        Type::Ptr,
    );
    let dst = if fill.offset != 0 {
        let off = value_of(
            body,
            do_set,
            InstData::Iconst {
                ty: Type::Ptr,
                imm: u128::from(fill.offset as i64 as u64),
            },
            Type::Ptr,
        );
        value_of(
            body,
            do_set,
            InstData::Binary {
                op: BinaryOp::Iadd,
                args: [base_ptr, off],
            },
            Type::Ptr,
        )
    } else {
        base_ptr
    };
    let set_val = if let Some(byte) = fill_byte {
        value_of(
            body,
            do_set,
            InstData::Iconst {
                ty: Type::I8,
                imm: u128::from(byte),
            },
            Type::I8,
        )
    } else {
        fill.value
    };
    body.append_inst(do_set, InstData::Memset { args: [dst, set_val, len] }, &[]);
    let to_exit = body.make_block_call(exit_block, &exit_args);
    body.append_inst(do_set, InstData::Jump { dest: to_exit }, &[]);
    let at = body.layout.iter().position(|block| *block == fill.header).expect("header placed");
    body.layout.splice(at..at, [guard, do_set]);
}

fn apply(body: &mut Body, fill: &Fill) {
    if fill.stride == 1 {
        apply_memset(body, fill, uniform_fill_byte(body, fill.value, 1));
        return;
    }
    if let Some(byte) = uniform_fill_byte(body, fill.value, fill.stride) {
        apply_memset(body, fill, Some(byte));
        return;
    }
    let lanes = match fill.stride {
        1 => Lanes::I8x16,
        2 => Lanes::I16x8,
        4 => Lanes::I32x4,
        _ => Lanes::I64x2,
    };
    let per_vector = u128::from(VECTOR_BYTES / fill.stride);
    let step = if armed(Canary::OptFill) { per_vector + 1 } else { per_vector };
    let term = body.blocks[fill.pre].insts.pop().expect("preheader terminator");
    let splat_arg = if let Some(imm) = iconst_of(body, fill.value) {
        let ty = body.value_type(fill.value);
        value_of(body, fill.pre, InstData::Iconst { ty, imm: imm & ty.mask() }, ty)
    } else {
        fill.value
    };
    let splat = value_of(body, fill.pre, InstData::Splat { lanes, arg: splat_arg }, Type::V128);
    let bound = if let Some(imm) = fill.bound_const {
        value_of(body, fill.pre, InstData::Iconst { ty: Type::I64, imm }, Type::I64)
    } else {
        fill.bound
    };
    body.blocks[fill.pre].insts.push(term);
    let test = body.make_block();
    let room = body.make_block();
    let store = body.make_block();
    let index = body.append_block_param(test, Type::I64);
    let start = body.block_call_args(fill.entry_call).to_vec();
    set_call(body, fill.entry_call, test, &start);
    let below = value_of(
        body,
        test,
        InstData::Icmp {
            cond: IntCC::Ult,
            args: [index, bound],
        },
        Type::I8,
    );
    let to_room = body.make_block_call(room, &[]);
    let to_header = body.make_block_call(fill.header, &[index]);
    body.append_inst(
        test,
        InstData::Brif {
            cond: below,
            then_dest: to_room,
            else_dest: to_header,
        },
        &[],
    );
    let left = value_of(
        body,
        room,
        InstData::Binary {
            op: BinaryOp::Isub,
            args: [bound, index],
        },
        Type::I64,
    );
    let width = value_of(
        body,
        room,
        InstData::Iconst {
            ty: Type::I64,
            imm: per_vector,
        },
        Type::I64,
    );
    let fits = value_of(
        body,
        room,
        InstData::Icmp {
            cond: IntCC::Uge,
            args: [left, width],
        },
        Type::I8,
    );
    let to_store = body.make_block_call(store, &[]);
    let to_tail = body.make_block_call(fill.header, &[index]);
    body.append_inst(
        room,
        InstData::Brif {
            cond: fits,
            then_dest: to_store,
            else_dest: to_tail,
        },
        &[],
    );
    let wide = value_of(
        body,
        store,
        InstData::Cast {
            op: CastOp::Bitcast,
            to: Type::Ptr,
            arg: index,
        },
        Type::Ptr,
    );
    let scale = value_of(
        body,
        store,
        InstData::Iconst {
            ty: Type::Ptr,
            imm: u128::from(fill.stride),
        },
        Type::Ptr,
    );
    let offset = value_of(
        body,
        store,
        InstData::Binary {
            op: BinaryOp::Imul,
            args: [wide, scale],
        },
        Type::Ptr,
    );
    let addr = value_of(
        body,
        store,
        InstData::Binary {
            op: BinaryOp::Iadd,
            args: [fill.base, offset],
        },
        Type::Ptr,
    );
    body.append_inst(
        store,
        InstData::Store {
            flags: MemFlags::aligned(1),
            offset: fill.offset,
            args: [splat, addr],
        },
        &[],
    );
    let advance = value_of(body, store, InstData::Iconst { ty: Type::I64, imm: step }, Type::I64);
    let after = value_of(
        body,
        store,
        InstData::Binary {
            op: BinaryOp::Iadd,
            args: [index, advance],
        },
        Type::I64,
    );
    if let Some(exit_block) = fill.single_exit {
        let more = value_of(
            body,
            store,
            InstData::Icmp {
                cond: IntCC::Ult,
                args: [after, bound],
            },
            Type::I8,
        );
        let back = body.make_block_call(test, &[after]);
        let done = body.make_block_call(exit_block, &[]);
        body.append_inst(
            store,
            InstData::Brif {
                cond: more,
                then_dest: back,
                else_dest: done,
            },
            &[],
        );
    } else {
        let back = body.make_block_call(test, &[after]);
        body.append_inst(store, InstData::Jump { dest: back }, &[]);
    }
    let at = body.layout.iter().position(|block| *block == fill.header).expect("header placed");
    body.layout.splice(at..at, [test, room, store]);
}
