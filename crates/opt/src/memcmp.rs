use crate::cfg::Cfg;
use crate::util::{def_data, iconst_of as util_iconst_of, new_inst, new_value, set_call};
use nanorust_ir::{
    BinaryOp, Block, BlockCall, Body, Callee, CastOp, DataInit, Inst, InstData, IntCC, Linkage, MemFlags, Module, Type, UnaryOp, Value,
    ValueDef,
};
use nanorust_sim_core::{Canary, armed};

pub const MEMCMP_INLINE_BYTES_MAX: u64 = 64;
pub const MEMCMP_ORDER_INLINE_BYTES_MAX: u64 = 8;
pub const MEMCMP_ORDER_WIDE_BYTES_MAX: u64 = 32;
const MEMCMP_ORDER_WIDE_SITES_MAX: usize = 8;

fn iconst_of(body: &Body, v: Value) -> Option<u64> {
    match def_data(body, v)? {
        InstData::Iconst { imm, .. } => u64::try_from(imm).ok(),
        InstData::Cast {
            op: CastOp::Bitcast | CastOp::Zext,
            arg,
            ..
        } => iconst_of(body, arg),
        _ => None,
    }
}

fn is_zero_const(body: &Body, v: Value) -> bool {
    iconst_of(body, v) == Some(0)
}

struct MemcmpSite {
    block: Block,
    inst: Inst,
    a: Value,
    b: Value,
    len: u64,
    cmps: Option<Vec<Inst>>,
}

fn is_memcmp_call(module: &Module, body: &Body, inst: Inst) -> Option<(Value, Value, Value, u64)> {
    let InstData::Call {
        callee: Callee::Direct(fid),
        args,
    } = body.insts[inst]
    else {
        return None;
    };
    let func = module.func(fid);
    if func.linkage != Linkage::Import {
        return None;
    }
    if func.name != "memcmp" && func.name != "bcmp" {
        return None;
    }
    let call_args = body.list(args);
    if call_args.len() != 3 {
        return None;
    }
    let results = body.inst_results(inst);
    if results.len() != 1 || body.value_type(results[0]) != Type::I32 {
        return None;
    }
    let len = iconst_of(body, call_args[2])?;
    if len > MEMCMP_INLINE_BYTES_MAX {
        return None;
    }
    Some((results[0], call_args[0], call_args[1], len))
}

fn collect_zero_cmps(body: &Body, val: Value) -> Option<Vec<Inst>> {
    let mut cmps = Vec::new();
    for &block in &body.layout {
        for &inst in &body.blocks[block].insts {
            let mut uses = 0u32;
            body.for_each_arg(inst, |arg| {
                if arg == val {
                    uses += 1;
                }
            });
            if body.insts[inst].is_terminator() {
                crate::cfg::for_each_successor(body, inst, |call| {
                    for &arg in body.block_call_args(call) {
                        if arg == val {
                            uses += 1;
                        }
                    }
                });
            }
            if uses == 0 {
                continue;
            }
            if uses != 1 {
                return None;
            }
            match body.insts[inst] {
                InstData::Icmp {
                    cond: IntCC::Eq | IntCC::Ne,
                    args: [x, y],
                } if (x == val && is_zero_const(body, y)) || (y == val && is_zero_const(body, x)) => {
                    cmps.push(inst);
                }
                InstData::Brif { cond, .. } if cond == val && !armed(Canary::MemcmpSkipsBranchUse) => {
                    cmps.push(inst);
                }
                InstData::Select { args: [c, _, _] } if c == val => {
                    cmps.push(inst);
                }
                _ => return None,
            }
        }
    }
    Some(cmps)
}

fn chunk_plan(len: u64) -> Vec<(i32, Type)> {
    let mut chunks = Vec::new();
    let mut off = 0u64;
    while off + 8 <= len {
        chunks.push((off as i32, Type::I64));
        off += 8;
    }
    if off + 4 <= len {
        chunks.push((off as i32, Type::I32));
        off += 4;
    }
    if off + 2 <= len {
        chunks.push((off as i32, Type::I16));
        off += 2;
    }
    if off < len {
        chunks.push((off as i32, Type::I8));
    }
    chunks
}

fn make_inst_unplaced(body: &mut Body, data: InstData, result_types: &[Type]) -> (Inst, Value) {
    let inst = body.make_inst(data, result_types);
    let val = body.inst_results(inst)[0];
    (inst, val)
}

fn expand_site(body: &mut Body, site: &MemcmpSite) {
    let mut inserted = Vec::new();
    let (acc, acc_ty) = if site.len == 0 {
        let (ic, v) = make_inst_unplaced(body, InstData::Iconst { ty: Type::I32, imm: 0 }, &[Type::I32]);
        inserted.push(ic);
        (v, Type::I32)
    } else {
        let chunks = chunk_plan(site.len);
        let acc_ty = chunks[0].1;
        let flags = MemFlags::aligned(1);
        let mut diffs = Vec::with_capacity(chunks.len());
        for (offset, ty) in chunks {
            let (la_i, la) = make_inst_unplaced(
                body,
                InstData::Load {
                    ty,
                    flags,
                    offset,
                    addr: site.a,
                },
                &[ty],
            );
            inserted.push(la_i);
            let (lb_i, lb) = make_inst_unplaced(
                body,
                InstData::Load {
                    ty,
                    flags,
                    offset,
                    addr: site.b,
                },
                &[ty],
            );
            inserted.push(lb_i);
            let (xr_i, xr) = make_inst_unplaced(
                body,
                InstData::Binary {
                    op: BinaryOp::Bxor,
                    args: [la, lb],
                },
                &[ty],
            );
            inserted.push(xr_i);
            let diff = if ty == acc_ty {
                xr
            } else {
                let (zx_i, zx) = make_inst_unplaced(
                    body,
                    InstData::Cast {
                        op: CastOp::Zext,
                        to: acc_ty,
                        arg: xr,
                    },
                    &[acc_ty],
                );
                inserted.push(zx_i);
                zx
            };
            diffs.push(diff);
        }
        while diffs.len() > 1 {
            let mut next = Vec::with_capacity(diffs.len().div_ceil(2));
            let mut i = 0;
            while i + 1 < diffs.len() {
                let (or_i, or_v) = make_inst_unplaced(
                    body,
                    InstData::Binary {
                        op: BinaryOp::Bor,
                        args: [diffs[i], diffs[i + 1]],
                    },
                    &[acc_ty],
                );
                inserted.push(or_i);
                next.push(or_v);
                i += 2;
            }
            if i < diffs.len() {
                next.push(diffs[i]);
            }
            diffs = next;
        }
        (diffs[0], acc_ty)
    };
    let (zero_i, zero) = make_inst_unplaced(body, InstData::Iconst { ty: acc_ty, imm: 0 }, &[acc_ty]);
    inserted.push(zero_i);
    let cmps = site.cmps.as_deref().unwrap_or(&[]);
    let needs_bool = cmps
        .iter()
        .any(|&i| matches!(body.insts[i], InstData::Brif { .. } | InstData::Select { .. }));
    let ne_val = if needs_bool {
        let (ne_i, ne_v) = make_inst_unplaced(
            body,
            InstData::Icmp {
                cond: IntCC::Ne,
                args: [acc, zero],
            },
            &[Type::I8],
        );
        inserted.push(ne_i);
        Some(ne_v)
    } else {
        None
    };
    let block_insts = &mut body.blocks[site.block].insts;
    let pos = block_insts.iter().position(|&i| i == site.inst).expect("memcmp call in block");
    block_insts.splice(pos..=pos, inserted);
    for &cmp_inst in cmps {
        match body.insts[cmp_inst] {
            InstData::Icmp { cond, .. } => {
                body.insts[cmp_inst] = InstData::Icmp { cond, args: [acc, zero] };
            }
            InstData::Brif { then_dest, else_dest, .. } => {
                body.insts[cmp_inst] = InstData::Brif {
                    cond: ne_val.expect("ne_val for brif"),
                    then_dest,
                    else_dest,
                };
            }
            InstData::Select { args: [_, t, e] } => {
                body.insts[cmp_inst] = InstData::Select {
                    args: [ne_val.expect("ne_val for select"), t, e],
                };
            }
            _ => {}
        }
    }
}

fn expand_order_site(body: &mut Body, site: &MemcmpSite) {
    assert!(matches!(site.len, 0 | 1 | 2 | 4 | 8));
    let mut inserted = Vec::new();
    let flags = MemFlags::aligned(1);
    let final_data = match site.len {
        0 => InstData::Iconst { ty: Type::I32, imm: 0 },
        1 => {
            let (la_i, la) = make_inst_unplaced(
                body,
                InstData::Load {
                    ty: Type::I8,
                    flags,
                    offset: 0,
                    addr: site.a,
                },
                &[Type::I8],
            );
            inserted.push(la_i);
            let (lb_i, lb) = make_inst_unplaced(
                body,
                InstData::Load {
                    ty: Type::I8,
                    flags,
                    offset: 0,
                    addr: site.b,
                },
                &[Type::I8],
            );
            inserted.push(lb_i);
            let (za_i, za) = make_inst_unplaced(
                body,
                InstData::Cast {
                    op: CastOp::Zext,
                    to: Type::I32,
                    arg: la,
                },
                &[Type::I32],
            );
            inserted.push(za_i);
            let (zb_i, zb) = make_inst_unplaced(
                body,
                InstData::Cast {
                    op: CastOp::Zext,
                    to: Type::I32,
                    arg: lb,
                },
                &[Type::I32],
            );
            inserted.push(zb_i);
            InstData::Binary {
                op: BinaryOp::Isub,
                args: [za, zb],
            }
        }
        2 => {
            let (la_i, la) = make_inst_unplaced(
                body,
                InstData::Load {
                    ty: Type::I16,
                    flags,
                    offset: 0,
                    addr: site.a,
                },
                &[Type::I16],
            );
            inserted.push(la_i);
            let (lb_i, lb) = make_inst_unplaced(
                body,
                InstData::Load {
                    ty: Type::I16,
                    flags,
                    offset: 0,
                    addr: site.b,
                },
                &[Type::I16],
            );
            inserted.push(lb_i);
            let (ba_i, ba) = make_inst_unplaced(
                body,
                InstData::Unary {
                    op: UnaryOp::Bswap,
                    arg: la,
                },
                &[Type::I16],
            );
            inserted.push(ba_i);
            let (bb_i, bb) = make_inst_unplaced(
                body,
                InstData::Unary {
                    op: UnaryOp::Bswap,
                    arg: lb,
                },
                &[Type::I16],
            );
            inserted.push(bb_i);
            let (za_i, za) = make_inst_unplaced(
                body,
                InstData::Cast {
                    op: CastOp::Zext,
                    to: Type::I32,
                    arg: ba,
                },
                &[Type::I32],
            );
            inserted.push(za_i);
            let (zb_i, zb) = make_inst_unplaced(
                body,
                InstData::Cast {
                    op: CastOp::Zext,
                    to: Type::I32,
                    arg: bb,
                },
                &[Type::I32],
            );
            inserted.push(zb_i);
            InstData::Binary {
                op: BinaryOp::Isub,
                args: [za, zb],
            }
        }
        4 | 8 => {
            let ty = if site.len == 4 { Type::I32 } else { Type::I64 };
            let (la_i, la) = make_inst_unplaced(
                body,
                InstData::Load {
                    ty,
                    flags,
                    offset: 0,
                    addr: site.a,
                },
                &[ty],
            );
            inserted.push(la_i);
            let (lb_i, lb) = make_inst_unplaced(
                body,
                InstData::Load {
                    ty,
                    flags,
                    offset: 0,
                    addr: site.b,
                },
                &[ty],
            );
            inserted.push(lb_i);
            let (ba_i, ba) = make_inst_unplaced(
                body,
                InstData::Unary {
                    op: UnaryOp::Bswap,
                    arg: la,
                },
                &[ty],
            );
            inserted.push(ba_i);
            let (bb_i, bb) = make_inst_unplaced(
                body,
                InstData::Unary {
                    op: UnaryOp::Bswap,
                    arg: lb,
                },
                &[ty],
            );
            inserted.push(bb_i);
            let (gt_i, gt) = make_inst_unplaced(
                body,
                InstData::Icmp {
                    cond: IntCC::Ugt,
                    args: [ba, bb],
                },
                &[Type::I8],
            );
            inserted.push(gt_i);
            let (lt_i, lt) = make_inst_unplaced(
                body,
                InstData::Icmp {
                    cond: IntCC::Ult,
                    args: [ba, bb],
                },
                &[Type::I8],
            );
            inserted.push(lt_i);
            let (zgt_i, zgt) = make_inst_unplaced(
                body,
                InstData::Cast {
                    op: CastOp::Zext,
                    to: Type::I32,
                    arg: gt,
                },
                &[Type::I32],
            );
            inserted.push(zgt_i);
            let (zlt_i, zlt) = make_inst_unplaced(
                body,
                InstData::Cast {
                    op: CastOp::Zext,
                    to: Type::I32,
                    arg: lt,
                },
                &[Type::I32],
            );
            inserted.push(zlt_i);
            InstData::Binary {
                op: BinaryOp::Isub,
                args: [zgt, zlt],
            }
        }
        _ => unreachable!(),
    };
    body.insts[site.inst] = final_data;
    if !inserted.is_empty() {
        let block_insts = &mut body.blocks[site.block].insts;
        let pos = block_insts.iter().position(|&i| i == site.inst).expect("memcmp call in block");
        block_insts.splice(pos..pos, inserted);
    }
}

fn expand_order_wide_site(body: &mut Body, site: &MemcmpSite) {
    let chunks = chunk_plan(site.len);
    assert!(chunks.len() >= 2 && chunks.len() <= 4);
    let pos = body.blocks[site.block]
        .insts
        .iter()
        .position(|&i| i == site.inst)
        .expect("memcmp call in block");
    let dst = body.inst_results(site.inst)[0];
    let cold = body.blocks[site.block].cold;
    let cont = body.make_block();
    body.blocks[cont].cold = cold;
    let tail = body.blocks[site.block].insts.split_off(pos + 1);
    body.blocks[site.block].insts.pop();
    body.values[dst].def = ValueDef::Param(cont, 0);
    body.blocks[cont].params.push(dst);
    body.blocks[cont].insts = tail;

    let diff = body.make_block();
    body.blocks[diff].cold = cold;
    let dx = body.append_block_param(diff, Type::I64);
    let dy = body.append_block_param(diff, Type::I64);
    {
        let mut out = Vec::with_capacity(8);
        let bx = new_value(
            body,
            &mut out,
            InstData::Unary {
                op: UnaryOp::Bswap,
                arg: dx,
            },
            Type::I64,
        );
        let by = new_value(
            body,
            &mut out,
            InstData::Unary {
                op: UnaryOp::Bswap,
                arg: dy,
            },
            Type::I64,
        );
        let gt = new_value(
            body,
            &mut out,
            InstData::Icmp {
                cond: IntCC::Ugt,
                args: [bx, by],
            },
            Type::I8,
        );
        let lt = new_value(
            body,
            &mut out,
            InstData::Icmp {
                cond: IntCC::Ult,
                args: [bx, by],
            },
            Type::I8,
        );
        let zgt = new_value(
            body,
            &mut out,
            InstData::Cast {
                op: CastOp::Zext,
                to: Type::I32,
                arg: gt,
            },
            Type::I32,
        );
        let zlt = new_value(
            body,
            &mut out,
            InstData::Cast {
                op: CastOp::Zext,
                to: Type::I32,
                arg: lt,
            },
            Type::I32,
        );
        let res = new_value(
            body,
            &mut out,
            InstData::Binary {
                op: BinaryOp::Isub,
                args: [zgt, zlt],
            },
            Type::I32,
        );
        let dest = body.make_block_call(cont, &[res]);
        new_inst(body, &mut out, InstData::Jump { dest }, &[]);
        body.blocks[diff].insts = out;
    }

    let mut step_blocks = Vec::with_capacity(chunks.len());
    step_blocks.push(site.block);
    for _ in 1..chunks.len() {
        let b = body.make_block();
        body.blocks[b].cold = cold;
        step_blocks.push(b);
    }

    let flags = MemFlags::aligned(1);
    for (i, &(offset, ty)) in chunks.iter().enumerate() {
        let mut out = Vec::with_capacity(10);
        let la = new_value(
            body,
            &mut out,
            InstData::Load {
                ty,
                flags,
                offset,
                addr: site.a,
            },
            ty,
        );
        let lb = new_value(
            body,
            &mut out,
            InstData::Load {
                ty,
                flags,
                offset,
                addr: site.b,
            },
            ty,
        );
        if i + 1 < chunks.len() {
            assert_eq!(ty, Type::I64);
            let eq = new_value(
                body,
                &mut out,
                InstData::Icmp {
                    cond: IntCC::Eq,
                    args: [la, lb],
                },
                Type::I8,
            );
            let then_dest = body.make_block_call(step_blocks[i + 1], &[]);
            let else_dest = body.make_block_call(diff, &[la, lb]);
            new_inst(
                body,
                &mut out,
                InstData::Brif {
                    cond: eq,
                    then_dest,
                    else_dest,
                },
                &[],
            );
        } else if ty == Type::I64 {
            let dest = body.make_block_call(diff, &[la, lb]);
            new_inst(body, &mut out, InstData::Jump { dest }, &[]);
        } else {
            assert_eq!(ty, Type::I32);
            let ba = new_value(
                body,
                &mut out,
                InstData::Unary {
                    op: UnaryOp::Bswap,
                    arg: la,
                },
                Type::I32,
            );
            let bb = new_value(
                body,
                &mut out,
                InstData::Unary {
                    op: UnaryOp::Bswap,
                    arg: lb,
                },
                Type::I32,
            );
            let gt = new_value(
                body,
                &mut out,
                InstData::Icmp {
                    cond: IntCC::Ugt,
                    args: [ba, bb],
                },
                Type::I8,
            );
            let lt = new_value(
                body,
                &mut out,
                InstData::Icmp {
                    cond: IntCC::Ult,
                    args: [ba, bb],
                },
                Type::I8,
            );
            let zgt = new_value(
                body,
                &mut out,
                InstData::Cast {
                    op: CastOp::Zext,
                    to: Type::I32,
                    arg: gt,
                },
                Type::I32,
            );
            let zlt = new_value(
                body,
                &mut out,
                InstData::Cast {
                    op: CastOp::Zext,
                    to: Type::I32,
                    arg: lt,
                },
                Type::I32,
            );
            let res = new_value(
                body,
                &mut out,
                InstData::Binary {
                    op: BinaryOp::Isub,
                    args: [zgt, zlt],
                },
                Type::I32,
            );
            let dest = body.make_block_call(cont, &[res]);
            new_inst(body, &mut out, InstData::Jump { dest }, &[]);
        }
        body.blocks[step_blocks[i]].insts.extend(out);
    }

    let lpos = body.layout.iter().position(|&b| b == site.block).expect("site block in layout");
    let mut inserted_blocks = Vec::with_capacity(chunks.len() + 1);
    inserted_blocks.push(diff);
    inserted_blocks.push(cont);
    inserted_blocks.extend_from_slice(&step_blocks[1..]);
    body.layout.splice((lpos + 1)..(lpos + 1), inserted_blocks);
}

pub fn run(module: &Module, body: &mut Body, profile: crate::OptProfile) -> bool {
    let allow_wide_order = !profile.is_size() && body.blocks.len() <= 512;
    let mut sites = Vec::new();
    let mut wide_sites = Vec::new();
    for &block in &body.layout {
        let block_cold = body.blocks[block].cold;
        for &inst in &body.blocks[block].insts {
            let Some((dst, a, b, len)) = is_memcmp_call(module, body, inst) else {
                continue;
            };
            if let Some(cmps) = collect_zero_cmps(body, dst) {
                sites.push(MemcmpSite {
                    block,
                    inst,
                    a,
                    b,
                    len,
                    cmps: Some(cmps),
                });
            } else if len <= MEMCMP_ORDER_INLINE_BYTES_MAX && matches!(len, 0 | 1 | 2 | 4 | 8) {
                sites.push(MemcmpSite {
                    block,
                    inst,
                    a,
                    b,
                    len,
                    cmps: None,
                });
            } else if allow_wide_order
                && !block_cold
                && wide_sites.len() < MEMCMP_ORDER_WIDE_SITES_MAX
                && len <= MEMCMP_ORDER_WIDE_BYTES_MAX
                && matches!(len, 12 | 16 | 20 | 24 | 28 | 32)
            {
                wide_sites.push(MemcmpSite {
                    block,
                    inst,
                    a,
                    b,
                    len,
                    cmps: None,
                });
            }
        }
    }
    if sites.is_empty() && wide_sites.is_empty() {
        return false;
    }
    for site in &sites {
        if site.cmps.is_some() {
            expand_site(body, site);
        } else {
            expand_order_site(body, site);
        }
    }
    for site in wide_sites.iter().rev() {
        expand_order_wide_site(body, site);
    }
    true
}

pub const BYTE_LOOP_MAX_BYTES: u64 = 64;
const BYTE_LOOPS_PER_FUNC_MAX: usize = 16;

enum ByteCompareKind {
    ConstByte(u8),
    RuntimeByte(Value),
    TwoBuffers { base2: Value, off2: i64 },
}

struct ByteLoop {
    header: Block,
    latch: Block,
    pre: Block,
    done_dest: BlockCall,
    early_dest: BlockCall,
    base: Value,
    off: i64,
    len: u64,
    kind: ByteCompareKind,
    done_const_args: Vec<(usize, Type, u128)>,
    early_const_args: Vec<(usize, Type, u128)>,
}

fn value_in_loop(body: &Body, inst_block: &[u32], header: Block, latch: Block, v: Value) -> bool {
    let v = body.resolve(v);
    match body.values[v].def {
        ValueDef::Param(b, _) => b == header || b == latch,
        ValueDef::Result(inst, _) => {
            let bi = inst_block.get(inst.index()).copied().unwrap_or(u32::MAX);
            bi == header.0 || bi == latch.0
        }
        ValueDef::Alias(_) | ValueDef::Unused => false,
    }
}

fn strip_ptr_cast(body: &Body, v: Value) -> Value {
    let mut cur = body.resolve(v);
    for _ in 0..4 {
        match def_data(body, cur) {
            Some(InstData::Cast {
                op: CastOp::Bitcast | CastOp::Zext,
                arg,
                ..
            }) => cur = body.resolve(arg),
            _ => break,
        }
    }
    cur
}

fn peel_ptr_with_offset(body: &Body, addr: Value, extra: i64) -> Option<(Value, i64)> {
    let mut cur = body.resolve(addr);
    let mut total = extra;
    for _ in 0..8 {
        match def_data(body, cur) {
            Some(InstData::Binary {
                op: BinaryOp::Iadd,
                args: [a, b],
            }) => {
                if let Some(k) = util_iconst_of(body, b) {
                    total = total.checked_add(k as i64)?;
                    cur = body.resolve(a);
                } else if let Some(k) = util_iconst_of(body, a) {
                    total = total.checked_add(k as i64)?;
                    cur = body.resolve(b);
                } else {
                    break;
                }
            }
            Some(InstData::Binary {
                op: BinaryOp::Isub,
                args: [a, b],
            }) => {
                if let Some(k) = util_iconst_of(body, b) {
                    total = total.checked_sub(k as i64)?;
                    cur = body.resolve(a);
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    Some((cur, total))
}

fn inst_covers_range(body: &Body, inst: Inst, target_root: Value, total_off: i64, len: u64) -> bool {
    match body.insts[inst] {
        InstData::Load { ty, addr, offset, flags } if !flags.volatile => {
            if let Some((r, off)) = peel_ptr_with_offset(body, addr, i64::from(offset))
                && r == target_root
                && off <= total_off
            {
                let d_sz = u64::from(ty.bytes());
                let delta = (total_off - off) as u64;
                return delta.checked_add(len).is_some_and(|need| need <= d_sz);
            }
            false
        }
        InstData::Store { args, offset, flags } if !flags.volatile => {
            if let Some((r, off)) = peel_ptr_with_offset(body, args[1], i64::from(offset))
                && r == target_root
                && off <= total_off
            {
                let d_sz = u64::from(body.value_type(args[0]).bytes());
                let delta = (total_off - off) as u64;
                return delta.checked_add(len).is_some_and(|need| need <= d_sz);
            }
            false
        }
        InstData::Memcpy { args } | InstData::Memmove { args } => {
            let Some(sz) = util_iconst_of(body, args[2]).and_then(|v| u64::try_from(v).ok()) else {
                return false;
            };
            for &ptr in &[args[0], args[1]] {
                if let Some((r, off)) = peel_ptr_with_offset(body, ptr, 0)
                    && r == target_root
                    && off <= total_off
                {
                    let delta = (total_off - off) as u64;
                    if delta.checked_add(len).is_some_and(|need| need <= sz) {
                        return true;
                    }
                }
            }
            false
        }
        InstData::Memset { args } => {
            let Some(sz) = util_iconst_of(body, args[2]).and_then(|v| u64::try_from(v).ok()) else {
                return false;
            };
            if let Some((r, off)) = peel_ptr_with_offset(body, args[0], 0)
                && r == target_root
                && off <= total_off
            {
                let delta = (total_off - off) as u64;
                return delta.checked_add(len).is_some_and(|need| need <= sz);
            }
            false
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn proven_deref(module: &Module, body: &Body, cfg: &Cfg, noalias: &[Option<u32>], header: Block, addr: Value, off: i64, len: u64) -> bool {
    let Some((root, total_off)) = peel_ptr_with_offset(body, addr, off) else {
        return false;
    };
    let root = body.resolve(root);
    if let Some(data) = def_data(body, root) {
        match data {
            InstData::StackAddr { slot, offset: base_off } => {
                let Some(start) = total_off.checked_add(i64::from(base_off)) else {
                    return false;
                };
                if start >= 0 {
                    let sz = u64::from(body.slots[slot].size);
                    return (start as u64).checked_add(len).is_some_and(|end| end <= sz);
                }
                return false;
            }
            InstData::DataAddr { data, offset: base_off } => {
                let resolved = module.resolve_data_alias(data);
                let obj = module.data(resolved);
                if obj.tls {
                    return false;
                }
                let sz = match obj.init.as_ref() {
                    Some(DataInit::Zeros(n)) => *n,
                    Some(DataInit::Bytes { bytes, .. }) => bytes.len() as u64,
                    Some(DataInit::Alias(_)) | None => return false,
                };
                let Some(start) = total_off.checked_add(i64::from(base_off)) else {
                    return false;
                };
                if start >= 0 {
                    return (start as u64).checked_add(len).is_some_and(|end| end <= sz);
                }
                return false;
            }
            _ => {}
        }
    }
    if let ValueDef::Param(entry, idx) = body.values[root].def
        && entry == body.entry()
        && let Some(Some(bytes)) = noalias.get(idx as usize)
        && *bytes > 0
        && total_off >= 0
    {
        return (total_off as u64).checked_add(len).is_some_and(|end| end <= u64::from(*bytes));
    }
    let mut cur = cfg.idom_of(header);
    let mut steps = 0usize;
    while let Some(dom) = cur {
        if steps >= 16 {
            break;
        }
        steps += 1;
        let insts = &body.blocks[dom].insts;
        for &inst in insts.iter().rev() {
            match body.insts[inst] {
                InstData::Call { .. } | InstData::Invoke { .. } | InstData::TailCall { .. } => return false,
                _ => {
                    if inst_covers_range(body, inst, root, total_off, len) {
                        return true;
                    }
                }
            }
        }
        cur = cfg.idom_of(dom);
    }
    false
}

fn read_const_data_chunk(module: &Module, body: &Body, base: Value, off: i64, ty: Type) -> Option<u128> {
    let (root, total_off) = peel_ptr_with_offset(body, base, off)?;
    let InstData::DataAddr { data, offset: base_off } = def_data(body, root)? else {
        return None;
    };
    let resolved = module.resolve_data_alias(data);
    let obj = module.data(resolved);
    if obj.mutable || obj.tls {
        return None;
    }
    let start = total_off.checked_add(i64::from(base_off))?;
    if start < 0 {
        return None;
    }
    let start = start as u64;
    let size = u64::from(ty.bytes());
    let end = start.checked_add(size)?;
    match obj.init.as_ref()? {
        DataInit::Zeros(n) => {
            if end <= *n {
                Some(0)
            } else {
                None
            }
        }
        DataInit::Bytes { bytes, relocs } => {
            if end > bytes.len() as u64 {
                return None;
            }
            for reloc in relocs {
                let rs = u64::from(reloc.offset);
                if rs < end && start < rs + 8 {
                    return None;
                }
            }
            let slice = &bytes[start as usize..end as usize];
            let mut val = 0u128;
            for (i, &b) in slice.iter().enumerate() {
                val |= u128::from(b) << (i * 8);
            }
            Some(val)
        }
        DataInit::Alias(_) => None,
    }
}

fn incoming_args_from(body: &Body, pred: Block, target: Block) -> Option<Vec<Value>> {
    let term = body.terminator(pred)?;
    let mut found: Option<Vec<Value>> = None;
    let mut hits = 0usize;
    let mut visit = |call: BlockCall| {
        if body.block_call(call).block == target {
            hits += 1;
            found = Some(body.block_call_args(call).to_vec());
        }
    };
    match body.insts[term] {
        InstData::Jump { dest } => visit(dest),
        InstData::Brif { then_dest, else_dest, .. } => {
            visit(then_dest);
            visit(else_dest);
        }
        InstData::Switch { table, .. } => {
            let sw = &body.jump_tables[table];
            visit(sw.default);
            for &(_, dest) in &sw.cases {
                visit(dest);
            }
        }
        InstData::Invoke { normal, cleanup, .. } => {
            visit(normal);
            visit(cleanup);
        }
        _ => return None,
    }
    if hits == 1 { found } else { None }
}

fn clear_block_call_args_to(body: &mut Body, pred: Block, target: Block) {
    let Some(term) = body.terminator(pred) else {
        return;
    };
    let mut calls: Vec<BlockCall> = Vec::new();
    match body.insts[term] {
        InstData::Jump { dest } => calls.push(dest),
        InstData::Brif { then_dest, else_dest, .. } => {
            calls.push(then_dest);
            calls.push(else_dest);
        }
        InstData::Switch { table, .. } => {
            let sw = &body.jump_tables[table];
            calls.push(sw.default);
            for &(_, dest) in &sw.cases {
                calls.push(dest);
            }
        }
        InstData::Invoke { normal, cleanup, .. } => {
            calls.push(normal);
            calls.push(cleanup);
        }
        _ => {}
    }
    for call in calls {
        if body.block_call(call).block == target {
            set_call(body, call, target, &[]);
        }
    }
}

fn check_no_outside_uses(body: &Body, inst_block: &[u32], header: Block, latch: Block) -> bool {
    for &b in &body.layout {
        if b == header || b == latch {
            continue;
        }
        for &inst in &body.blocks[b].insts {
            let mut escaped = false;
            body.for_each_arg(inst, |v| {
                if value_in_loop(body, inst_block, header, latch, v) {
                    escaped = true;
                }
            });
            if escaped {
                return false;
            }
        }
    }
    true
}

fn check_exit_args(body: &Body, inst_block: &[u32], header: Block, latch: Block, dest: BlockCall) -> Option<Vec<(usize, Type, u128)>> {
    let mut const_args = Vec::new();
    for (i, &arg) in body.block_call_args(dest).iter().enumerate() {
        if value_in_loop(body, inst_block, header, latch, arg) {
            let imm = util_iconst_of(body, arg)?;
            const_args.push((i, body.value_type(arg), imm));
        }
    }
    Some(const_args)
}

fn is_step_one(body: &Body, inst: Inst, iv: Value) -> bool {
    let InstData::Binary {
        op: BinaryOp::Iadd,
        args: [a, b],
    } = body.insts[inst]
    else {
        return false;
    };
    let a = body.resolve(a);
    let b = body.resolve(b);
    let iv = body.resolve(iv);
    (a == iv && util_iconst_of(body, b) == Some(1)) || (b == iv && util_iconst_of(body, a) == Some(1))
}

fn match_addr_base_plus_iv(body: &Body, inst_block: &[u32], header: Block, latch: Block, addr: Value, iv: Value) -> Option<Value> {
    let addr = body.resolve(addr);
    let iv = body.resolve(iv);
    let InstData::Binary {
        op: BinaryOp::Iadd,
        args: [a, b],
    } = def_data(body, addr)?
    else {
        return None;
    };
    if strip_ptr_cast(body, b) == iv && !value_in_loop(body, inst_block, header, latch, a) {
        return Some(body.resolve(a));
    }
    if strip_ptr_cast(body, a) == iv && !value_in_loop(body, inst_block, header, latch, b) {
        return Some(body.resolve(b));
    }
    None
}

fn match_single_byte_pred(
    body: &Body,
    inst_block: &[u32],
    header: Block,
    latch: Block,
    ld_val: Value,
    l_cond: Value,
    cont_on_true: bool,
) -> Option<ByteCompareKind> {
    let l_cond = body.resolve(l_cond);
    let ld_val = body.resolve(ld_val);
    if l_cond == ld_val {
        if !cont_on_true {
            return Some(ByteCompareKind::ConstByte(0));
        }
        return None;
    }
    let InstData::Icmp { cond, args: [x, y] } = def_data(body, l_cond)? else {
        return None;
    };
    let cont_on_eq = (cont_on_true && cond == IntCC::Eq) || (!cont_on_true && cond == IntCC::Ne);
    if !cont_on_eq {
        return None;
    }
    let x = body.resolve(x);
    let y = body.resolve(y);
    let other = if x == ld_val {
        y
    } else if y == ld_val {
        x
    } else {
        return None;
    };
    if let Some(k) = util_iconst_of(body, other) {
        return Some(ByteCompareKind::ConstByte((k & 0xff) as u8));
    }
    if !value_in_loop(body, inst_block, header, latch, other) && body.value_type(other) == Type::I8 {
        return Some(ByteCompareKind::RuntimeByte(other));
    }
    None
}

fn match_two_byte_pred(body: &Body, ld0: Value, ld1: Value, l_cond: Value, cont_on_true: bool) -> bool {
    let l_cond = body.resolve(l_cond);
    let ld0 = body.resolve(ld0);
    let ld1 = body.resolve(ld1);
    let Some(InstData::Icmp { cond, args: [x, y] }) = def_data(body, l_cond) else {
        return false;
    };
    let cont_on_eq = (cont_on_true && cond == IntCC::Eq) || (!cont_on_true && cond == IntCC::Ne);
    if !cont_on_eq {
        return false;
    }
    let x = body.resolve(x);
    let y = body.resolve(y);
    (x == ld0 && y == ld1) || (x == ld1 && y == ld0)
}

fn find_byte_loop(
    module: &Module,
    body: &Body,
    cfg: &Cfg,
    inst_block: &[u32],
    noalias: &[Option<u32>],
    header: Block,
    max_bytes: u64,
) -> Option<ByteLoop> {
    if body.blocks[header].catch || cfg.edges_in[header] != 2 {
        return None;
    }
    let preds = cfg.preds(header);
    if preds.len() != 2 {
        return None;
    }
    let latch = *preds.iter().find(|&&p| p != header && cfg.dominates(header, p))?;
    let pre = *preds.iter().find(|&&p| p != latch)?;
    if cfg.dominates(header, pre) {
        return None;
    }
    if body.blocks[latch].catch || cfg.preds(latch) != [header] || !body.blocks[latch].params.is_empty() {
        return None;
    }
    let hparams = &body.blocks[header].params;
    if hparams.is_empty() || hparams.len() > 2 {
        return None;
    }
    let pre_args = incoming_args_from(body, pre, header)?;
    if pre_args.len() != hparams.len() {
        return None;
    }
    let h_insts = &body.blocks[header].insts;
    let (&h_term, h_rest) = h_insts.split_last()?;
    let InstData::Brif {
        cond: h_cond,
        then_dest: h_then,
        else_dest: h_else,
    } = body.insts[h_term]
    else {
        return None;
    };
    for &inst in h_rest {
        match body.insts[inst] {
            InstData::Iconst { .. } | InstData::Icmp { .. } | InstData::Binary { .. } | InstData::Cast { .. } => {}
            _ => return None,
        }
    }
    let (enter_true, done_dest) = if body.block_call(h_then).block == latch && body.block_call_args(h_then).is_empty() {
        (true, h_else)
    } else if body.block_call(h_else).block == latch && body.block_call_args(h_else).is_empty() {
        (false, h_then)
    } else {
        return None;
    };
    let done_block = body.block_call(done_dest).block;
    if done_block == header || done_block == latch {
        return None;
    }
    let InstData::Icmp {
        cond: raw_h_cc,
        args: [hc_a, hc_b],
    } = def_data(body, h_cond)?
    else {
        return None;
    };
    let enter_cc = if enter_true { raw_h_cc } else { crate::fold::invert_cond(raw_h_cc) };

    let l_insts = &body.blocks[latch].insts;
    let (&l_term, l_rest) = l_insts.split_last()?;
    let InstData::Brif {
        cond: l_cond,
        then_dest: l_then,
        else_dest: l_else,
    } = body.insts[l_term]
    else {
        return None;
    };
    let (cont_on_true, cont_dest, early_dest) = if body.block_call(l_then).block == header {
        (true, l_then, l_else)
    } else if body.block_call(l_else).block == header {
        (false, l_else, l_then)
    } else {
        return None;
    };
    let early_block = body.block_call(early_dest).block;
    if early_block == header || early_block == latch {
        return None;
    }
    let latch_args = body.block_call_args(cont_dest);
    if latch_args.len() != hparams.len() {
        return None;
    }

    let mut loads: Vec<(Value, Value, i32)> = Vec::new();
    for &inst in l_rest {
        match body.insts[inst] {
            InstData::Load {
                ty: Type::I8,
                addr,
                offset,
                flags,
            } if !flags.volatile => {
                loads.push((body.inst_results(inst)[0], body.resolve(addr), offset));
                if loads.len() > 2 {
                    return None;
                }
            }
            InstData::Iconst { .. } | InstData::Icmp { .. } | InstData::Binary { .. } | InstData::Cast { .. } => {}
            _ => return None,
        }
    }
    if loads.is_empty() {
        return None;
    }

    for i in 0..hparams.len() {
        let next = body.resolve(latch_args[i]);
        let ValueDef::Result(next_inst, 0) = body.values[next].def else {
            return None;
        };
        if !is_step_one(body, next_inst, hparams[i]) {
            return None;
        }
    }

    let hc_a = body.resolve(hc_a);
    let hc_b = body.resolve(hc_b);

    let (base, off, len, kind) = if hparams.len() == 1 && body.value_type(hparams[0]) == Type::Ptr && {
        let iv = hparams[0];
        let (norm_cc, other) = if hc_a == iv {
            (enter_cc, hc_b)
        } else if hc_b == iv {
            (crate::fold::swap_cond(enter_cc), hc_a)
        } else {
            (IntCC::Eq, iv)
        };
        matches!(norm_cc, IntCC::Ne | IntCC::Ult) && other != iv && !value_in_loop(body, inst_block, header, latch, other)
    } {
        let iv = hparams[0];
        let base_in = body.resolve(pre_args[0]);
        if value_in_loop(body, inst_block, header, latch, base_in) {
            return None;
        }
        let end_val = if hc_a == iv { hc_b } else { hc_a };
        let (r_base, off_base) = peel_ptr_with_offset(body, base_in, 0)?;
        let (r_end, off_end) = peel_ptr_with_offset(body, end_val, 0)?;
        if r_base != r_end {
            return None;
        }
        let diff = off_end.checked_sub(off_base)?;
        if diff < 2 || diff as u64 > max_bytes {
            return None;
        }
        let len = diff as u64;
        if loads.len() != 1 || loads[0].1 != iv {
            return None;
        }
        let ld_val = loads[0].0;
        let ld_off = i64::from(loads[0].2);
        let cmp_kind = match_single_byte_pred(body, inst_block, header, latch, ld_val, l_cond, cont_on_true)?;
        (base_in, ld_off, len, cmp_kind)
    } else if hparams.len() == 2 && body.value_type(hparams[0]) == Type::Ptr && body.value_type(hparams[1]) == Type::Ptr && loads.len() == 2
    {
        let p0 = hparams[0];
        let p1 = hparams[1];
        let (bounded_idx, norm_cc, end_val) = if hc_a == p0 {
            (0usize, enter_cc, hc_b)
        } else if hc_b == p0 {
            (0usize, crate::fold::swap_cond(enter_cc), hc_a)
        } else if hc_a == p1 {
            (1usize, enter_cc, hc_b)
        } else if hc_b == p1 {
            (1usize, crate::fold::swap_cond(enter_cc), hc_a)
        } else {
            return None;
        };
        if !matches!(norm_cc, IntCC::Ne | IntCC::Ult) || value_in_loop(body, inst_block, header, latch, end_val) {
            return None;
        }
        let b0 = body.resolve(pre_args[0]);
        let b1 = body.resolve(pre_args[1]);
        if value_in_loop(body, inst_block, header, latch, b0) || value_in_loop(body, inst_block, header, latch, b1) {
            return None;
        }
        let bounded_base = if bounded_idx == 0 { b0 } else { b1 };
        let (r_base, off_base) = peel_ptr_with_offset(body, bounded_base, 0)?;
        let (r_end, off_end) = peel_ptr_with_offset(body, end_val, 0)?;
        if r_base != r_end {
            return None;
        }
        let diff = off_end.checked_sub(off_base)?;
        if diff < 2 || diff as u64 > max_bytes {
            return None;
        }
        let len = diff as u64;
        let (off0, off1) = if loads[0].1 == p0 && loads[1].1 == p1 {
            (i64::from(loads[0].2), i64::from(loads[1].2))
        } else if loads[0].1 == p1 && loads[1].1 == p0 {
            (i64::from(loads[1].2), i64::from(loads[0].2))
        } else {
            return None;
        };
        if !match_two_byte_pred(body, loads[0].0, loads[1].0, l_cond, cont_on_true) {
            return None;
        }
        (b0, off0, len, ByteCompareKind::TwoBuffers { base2: b1, off2: off1 })
    } else if hparams.len() == 1 {
        let iv = hparams[0];
        let iv_ty = body.value_type(iv);
        if !matches!(iv_ty, Type::I64 | Type::Ptr | Type::I32) {
            return None;
        }
        let start = u64::try_from(util_iconst_of(body, pre_args[0])?).ok()?;
        let (norm_cc, end_val) = if hc_a == iv {
            (enter_cc, hc_b)
        } else if hc_b == iv {
            (crate::fold::swap_cond(enter_cc), hc_a)
        } else {
            return None;
        };
        let end = u64::try_from(util_iconst_of(body, end_val)?).ok()?;
        let ok_cc = match norm_cc {
            IntCC::Ne | IntCC::Ult => true,
            IntCC::Slt => {
                let smax = (iv_ty.mask() >> 1) as u64;
                start <= smax && end <= smax
            }
            _ => false,
        };
        if !ok_cc || end <= start {
            return None;
        }
        let len = end - start;
        if len < 2 || len > max_bytes {
            return None;
        }
        let start_i64 = i64::try_from(start).ok()?;
        if loads.len() == 1 {
            let base_in = match_addr_base_plus_iv(body, inst_block, header, latch, loads[0].1, iv)?;
            let off_in = start_i64.checked_add(i64::from(loads[0].2))?;
            let cmp_kind = match_single_byte_pred(body, inst_block, header, latch, loads[0].0, l_cond, cont_on_true)?;
            (base_in, off_in, len, cmp_kind)
        } else {
            let b0 = match_addr_base_plus_iv(body, inst_block, header, latch, loads[0].1, iv)?;
            let b1 = match_addr_base_plus_iv(body, inst_block, header, latch, loads[1].1, iv)?;
            let o0 = start_i64.checked_add(i64::from(loads[0].2))?;
            let o1 = start_i64.checked_add(i64::from(loads[1].2))?;
            if !match_two_byte_pred(body, loads[0].0, loads[1].0, l_cond, cont_on_true) {
                return None;
            }
            (b0, o0, len, ByteCompareKind::TwoBuffers { base2: b1, off2: o1 })
        }
    } else {
        return None;
    };

    if i32::try_from(off).is_err() || i32::try_from(off.checked_add(len as i64)?).is_err() {
        return None;
    }
    if !proven_deref(module, body, cfg, noalias, header, base, off, len) {
        return None;
    }
    if let ByteCompareKind::TwoBuffers { base2, off2 } = kind {
        if i32::try_from(off2).is_err() || i32::try_from(off2.checked_add(len as i64)?).is_err() {
            return None;
        }
        if !proven_deref(module, body, cfg, noalias, header, base2, off2, len) {
            return None;
        }
    }
    if !check_no_outside_uses(body, inst_block, header, latch) {
        return None;
    }
    let done_const_args = check_exit_args(body, inst_block, header, latch, done_dest)?;
    let early_const_args = check_exit_args(body, inst_block, header, latch, early_dest)?;

    Some(ByteLoop {
        header,
        latch,
        pre,
        done_dest,
        early_dest,
        base,
        off,
        len,
        kind,
        done_const_args,
        early_const_args,
    })
}

fn byte_loop_chunks(len: u64) -> Vec<(i32, Type)> {
    let mut chunks = Vec::new();
    if len >= 8 {
        let mut off = 0u64;
        while off + 8 <= len {
            chunks.push((off as i32, Type::I64));
            off += 8;
        }
        match len - off {
            0 => {}
            1 => chunks.push((off as i32, Type::I8)),
            2 => chunks.push((off as i32, Type::I16)),
            4 => chunks.push((off as i32, Type::I32)),
            _ => chunks.push(((len - 8) as i32, Type::I64)),
        }
    } else if len >= 4 {
        chunks.push((0, Type::I32));
        match len - 4 {
            0 => {}
            1 => chunks.push((4, Type::I8)),
            2 => chunks.push((4, Type::I16)),
            _ => chunks.push(((len - 4) as i32, Type::I32)),
        }
    } else {
        chunks.push((0, Type::I16));
        if len == 3 {
            chunks.push((2, Type::I8));
        }
    }
    chunks
}

fn splat_byte(b: u8, ty: Type) -> u128 {
    let rep = u128::from(b) * 0x0101_0101_0101_0101u128;
    rep & ty.mask()
}

fn reduce_tree(body: &mut Body, out: &mut Vec<Inst>, op: BinaryOp, ty: Type, mut vals: Vec<Value>) -> Value {
    while vals.len() > 1 {
        let mut next = Vec::with_capacity(vals.len().div_ceil(2));
        let mut i = 0;
        while i + 1 < vals.len() {
            let v = new_value(
                body,
                out,
                InstData::Binary {
                    op,
                    args: [vals[i], vals[i + 1]],
                },
                ty,
            );
            next.push(v);
            i += 2;
        }
        if i < vals.len() {
            next.push(vals[i]);
        }
        vals = next;
    }
    vals[0]
}

fn apply_byte_loop(module: &Module, body: &mut Body, lp: &ByteLoop) {
    let chunks = byte_loop_chunks(lp.len);
    let acc_ty = chunks[0].1;
    let all_same_width = chunks.iter().all(|&(_, ty)| ty == acc_ty);
    let mut out: Vec<Inst> = Vec::with_capacity(chunks.len() * 3 + 8);

    if !lp.done_const_args.is_empty() {
        let target = body.block_call(lp.done_dest).block;
        let mut args = body.block_call_args(lp.done_dest).to_vec();
        for &(arg_idx, ty, imm) in &lp.done_const_args {
            args[arg_idx] = new_value(body, &mut out, InstData::Iconst { ty, imm }, ty);
        }
        set_call(body, lp.done_dest, target, &args);
    }
    if !lp.early_const_args.is_empty() {
        let target = body.block_call(lp.early_dest).block;
        let mut args = body.block_call_args(lp.early_dest).to_vec();
        for &(arg_idx, ty, imm) in &lp.early_const_args {
            args[arg_idx] = new_value(body, &mut out, InstData::Iconst { ty, imm }, ty);
        }
        set_call(body, lp.early_dest, target, &args);
    }

    let all_match = if matches!(lp.kind, ByteCompareKind::ConstByte(0xff)) && all_same_width {
        let mut words = Vec::with_capacity(chunks.len());
        for &(chunk_off, chunk_ty) in &chunks {
            let w = new_value(
                body,
                &mut out,
                InstData::Load {
                    ty: chunk_ty,
                    addr: lp.base,
                    offset: (lp.off as i32) + chunk_off,
                    flags: MemFlags::aligned(1),
                },
                chunk_ty,
            );
            words.push(w);
        }
        let acc = reduce_tree(body, &mut out, BinaryOp::Band, acc_ty, words);
        let ones = new_value(
            body,
            &mut out,
            InstData::Iconst {
                ty: acc_ty,
                imm: acc_ty.mask(),
            },
            acc_ty,
        );
        new_value(
            body,
            &mut out,
            InstData::Icmp {
                cond: IntCC::Eq,
                args: [acc, ones],
            },
            Type::I8,
        )
    } else {
        let runtime_splat = if let ByteCompareKind::RuntimeByte(byte_val) = lp.kind {
            let z = new_value(
                body,
                &mut out,
                InstData::Cast {
                    op: CastOp::Zext,
                    to: acc_ty,
                    arg: byte_val,
                },
                acc_ty,
            );
            let mul_k = new_value(
                body,
                &mut out,
                InstData::Iconst {
                    ty: acc_ty,
                    imm: 0x0101_0101_0101_0101u128 & acc_ty.mask(),
                },
                acc_ty,
            );
            Some(new_value(
                body,
                &mut out,
                InstData::Binary {
                    op: BinaryOp::Imul,
                    args: [z, mul_k],
                },
                acc_ty,
            ))
        } else {
            None
        };

        let mut diffs = Vec::with_capacity(chunks.len());
        for &(chunk_off, chunk_ty) in &chunks {
            let w = new_value(
                body,
                &mut out,
                InstData::Load {
                    ty: chunk_ty,
                    addr: lp.base,
                    offset: (lp.off as i32) + chunk_off,
                    flags: MemFlags::aligned(1),
                },
                chunk_ty,
            );
            let diff = match lp.kind {
                ByteCompareKind::ConstByte(0) => w,
                ByteCompareKind::ConstByte(k) => {
                    let c = new_value(
                        body,
                        &mut out,
                        InstData::Iconst {
                            ty: chunk_ty,
                            imm: splat_byte(k, chunk_ty),
                        },
                        chunk_ty,
                    );
                    new_value(
                        body,
                        &mut out,
                        InstData::Binary {
                            op: BinaryOp::Bxor,
                            args: [w, c],
                        },
                        chunk_ty,
                    )
                }
                ByteCompareKind::RuntimeByte(_) => {
                    let s = runtime_splat.expect("runtime splat computed");
                    let rhs = if chunk_ty == acc_ty {
                        s
                    } else {
                        new_value(
                            body,
                            &mut out,
                            InstData::Cast {
                                op: CastOp::Trunc,
                                to: chunk_ty,
                                arg: s,
                            },
                            chunk_ty,
                        )
                    };
                    new_value(
                        body,
                        &mut out,
                        InstData::Binary {
                            op: BinaryOp::Bxor,
                            args: [w, rhs],
                        },
                        chunk_ty,
                    )
                }
                ByteCompareKind::TwoBuffers { base2, off2 } => {
                    if let Some(imm) = read_const_data_chunk(module, body, base2, off2 + i64::from(chunk_off), chunk_ty) {
                        if imm == 0 {
                            w
                        } else {
                            let c = new_value(body, &mut out, InstData::Iconst { ty: chunk_ty, imm }, chunk_ty);
                            new_value(
                                body,
                                &mut out,
                                InstData::Binary {
                                    op: BinaryOp::Bxor,
                                    args: [w, c],
                                },
                                chunk_ty,
                            )
                        }
                    } else {
                        let w2 = new_value(
                            body,
                            &mut out,
                            InstData::Load {
                                ty: chunk_ty,
                                addr: base2,
                                offset: (off2 as i32) + chunk_off,
                                flags: MemFlags::aligned(1),
                            },
                            chunk_ty,
                        );
                        new_value(
                            body,
                            &mut out,
                            InstData::Binary {
                                op: BinaryOp::Bxor,
                                args: [w, w2],
                            },
                            chunk_ty,
                        )
                    }
                }
            };
            let wide = if chunk_ty == acc_ty {
                diff
            } else {
                new_value(
                    body,
                    &mut out,
                    InstData::Cast {
                        op: CastOp::Zext,
                        to: acc_ty,
                        arg: diff,
                    },
                    acc_ty,
                )
            };
            diffs.push(wide);
        }
        let acc = reduce_tree(body, &mut out, BinaryOp::Bor, acc_ty, diffs);
        let zero = new_value(body, &mut out, InstData::Iconst { ty: acc_ty, imm: 0 }, acc_ty);
        new_value(
            body,
            &mut out,
            InstData::Icmp {
                cond: IntCC::Eq,
                args: [acc, zero],
            },
            Type::I8,
        )
    };

    new_inst(
        body,
        &mut out,
        InstData::Brif {
            cond: all_match,
            then_dest: lp.done_dest,
            else_dest: lp.early_dest,
        },
        &[],
    );

    clear_block_call_args_to(body, lp.pre, lp.header);
    body.blocks[lp.header].params.clear();
    body.blocks[lp.header].insts = out;
}

thread_local! {
    static BYTE_LOOP_SCRATCH: std::cell::RefCell<(Vec<u32>, Vec<bool>, Vec<ByteLoop>)> = const {
        std::cell::RefCell::new((Vec::new(), Vec::new(), Vec::new()))
    };
}

pub fn run_byte_loops(module: &Module, body: &mut Body, noalias: &[Option<u32>], max_bytes: u64) -> bool {
    let max_bytes = max_bytes.min(BYTE_LOOP_MAX_BYTES);
    if max_bytes < 2 {
        return false;
    }
    let cfg = crate::cfg::borrow_cfg(body);
    BYTE_LOOP_SCRATCH.with(|cell| {
        let mut guard = cell.borrow_mut();
        let (inst_block, touched, matched) = &mut *guard;
        inst_block.clear();
        inst_block.resize(body.insts.len(), u32::MAX);
        for &block in &cfg.rpo {
            for &inst in &body.blocks[block].insts {
                inst_block[inst.index()] = block.0;
            }
        }
        matched.clear();
        touched.clear();
        touched.resize(body.blocks.len(), false);
        for &header in &cfg.rpo {
            if matched.len() >= BYTE_LOOPS_PER_FUNC_MAX {
                break;
            }
            if touched[header.index()] {
                continue;
            }
            if let Some(lp) = find_byte_loop(module, body, &cfg, inst_block, noalias, header, max_bytes) {
                if touched[lp.latch.index()] || touched[lp.pre.index()] {
                    continue;
                }
                touched[lp.header.index()] = true;
                touched[lp.latch.index()] = true;
                matched.push(lp);
            }
        }
        if matched.is_empty() {
            return false;
        }
        for lp in matched.iter() {
            apply_byte_loop(module, body, lp);
        }
        true
    })
}
