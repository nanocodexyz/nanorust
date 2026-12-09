use crate::util::def_data;
use nanorust_ir::{BinaryOp, Block, Body, Callee, CastOp, Inst, InstData, IntCC, Linkage, MemFlags, Module, Type, Value};

pub const MEMCMP_INLINE_BYTES_MAX: u64 = 32;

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
    cmps: Vec<Inst>,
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
    for &cmp_inst in &site.cmps {
        if let InstData::Icmp { cond, .. } = body.insts[cmp_inst.index()] {
            body.insts[cmp_inst.index()] = InstData::Icmp { cond, args: [acc, zero] };
        }
    }
}

pub fn run(module: &Module, body: &mut Body) -> bool {
    let mut sites = Vec::new();
    for &block in &body.layout {
        for &inst in &body.blocks[block.index()].insts {
            let Some((dst, a, b, len)) = is_memcmp_call(module, body, inst) else {
                continue;
            };
            let Some(cmps) = collect_zero_cmps(body, dst) else {
                continue;
            };
            sites.push(MemcmpSite {
                block,
                inst,
                a,
                b,
                len,
                cmps,
            });
        }
    }
    if sites.is_empty() {
        return false;
    }
    for site in &sites {
        expand_site(body, site);
    }
    true
}
