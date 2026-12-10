use crate::util::def_data;
use nanorust_ir::{BinaryOp, Block, Body, Callee, CastOp, Inst, InstData, IntCC, Linkage, MemFlags, Module, Type, UnaryOp, Value};
use nanorust_sim_core::{Canary, armed};

pub const MEMCMP_INLINE_BYTES_MAX: u64 = 64;
pub const MEMCMP_ORDER_INLINE_BYTES_MAX: u64 = 8;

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
    } = body.insts[inst.index()]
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
        for &inst in &body.blocks[block.index()].insts {
            let mut uses = 0u32;
            body.for_each_arg(inst, |arg| {
                if arg == val {
                    uses += 1;
                }
            });
            if body.insts[inst.index()].is_terminator() {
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
            match body.insts[inst.index()] {
                InstData::Icmp {
                    cond: IntCC::Eq | IntCC::Ne,
                    args: [x, y],
                } if (x == val && is_zero_const(body, y)) || (y == val && is_zero_const(body, x)) => {
                    cmps.push(inst);
                }
                InstData::Brif { cond, .. } if cond == val && !armed(Canary::MemcmpSkipsBranchUse) => {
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
    let block_insts = &mut body.blocks[site.block.index()].insts;
    let pos = block_insts.iter().position(|&i| i == site.inst).expect("memcmp call in block");
    block_insts.splice(pos..=pos, inserted);
    for &cmp_inst in site.cmps.as_deref().unwrap_or(&[]) {
        match body.insts[cmp_inst.index()] {
            InstData::Icmp { cond, .. } => body.insts[cmp_inst.index()] = InstData::Icmp { cond, args: [acc, zero] },
            InstData::Brif { then_dest, else_dest, .. } => {
                body.insts[cmp_inst.index()] = InstData::Brif {
                    cond: acc,
                    then_dest,
                    else_dest,
                }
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
    body.insts[site.inst.index()] = final_data;
    if !inserted.is_empty() {
        let block_insts = &mut body.blocks[site.block.index()].insts;
        let pos = block_insts.iter().position(|&i| i == site.inst).expect("memcmp call in block");
        block_insts.splice(pos..pos, inserted);
    }
}

pub fn run(module: &Module, body: &mut Body) -> bool {
    let mut sites = Vec::new();
    for &block in &body.layout {
        for &inst in &body.blocks[block.index()].insts {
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
            }
        }
    }
    if sites.is_empty() {
        return false;
    }
    for site in &sites {
        if site.cmps.is_some() {
            expand_site(body, site);
        } else {
            expand_order_site(body, site);
        }
    }
    true
}
