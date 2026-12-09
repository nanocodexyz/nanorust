use nanorust_ir::{Body, Callee, DataId, FuncId, InstData, Linkage, Module, SymbolRef, Type, Value};

#[derive(Clone, Copy, PartialEq, Eq)]
enum ConstVal {
    Int(Type, u128),
    Float(Type, u64),
    Data(DataId, i32),
    Func(FuncId),
}

impl ConstVal {
    fn ty(self) -> Type {
        match self {
            ConstVal::Int(ty, _) | ConstVal::Float(ty, _) => ty,
            ConstVal::Data(_, _) | ConstVal::Func(_) => Type::Ptr,
        }
    }

    fn to_inst(self) -> InstData {
        match self {
            ConstVal::Int(ty, imm) => InstData::Iconst { ty, imm },
            ConstVal::Float(ty, bits) => InstData::Fconst { ty, bits },
            ConstVal::Data(data, offset) => InstData::DataAddr { data, offset },
            ConstVal::Func(func) => InstData::FuncAddr { func },
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Lattice {
    Unseen,
    Const(ConstVal),
    Varying,
}

impl Lattice {
    fn meet(&mut self, value: Option<ConstVal>) {
        match (*self, value) {
            (Lattice::Varying, _) => {}
            (_, None) => *self = Lattice::Varying,
            (Lattice::Unseen, Some(c)) => *self = Lattice::Const(c),
            (Lattice::Const(prev), Some(c)) if prev == c => {}
            (Lattice::Const(_), Some(_)) => *self = Lattice::Varying,
        }
    }
}

fn const_of(body: &Body, value: Value) -> Option<ConstVal> {
    match crate::util::def_data(body, value)? {
        InstData::Iconst { ty, imm } => Some(ConstVal::Int(ty, imm & ty.mask())),
        InstData::Fconst { ty, bits } => Some(ConstVal::Float(ty, bits)),
        InstData::DataAddr { data, offset } => Some(ConstVal::Data(data, offset)),
        InstData::FuncAddr { func } => Some(ConstVal::Func(func)),
        _ => None,
    }
}

fn collect_address_taken(module: &Module) -> Vec<bool> {
    let mut taken = vec![false; module.funcs.len()];
    for data in &module.datas {
        if let Some(nanorust_ir::DataInit::Bytes { relocs, .. }) = &data.init {
            for reloc in relocs {
                if let SymbolRef::Func(func) = reloc.target {
                    taken[func.index()] = true;
                }
            }
        }
    }
    for function in &module.funcs {
        let Some(body) = &function.body else { continue };
        for &block in &body.layout {
            for &inst in &body.blocks[block.index()].insts {
                if let InstData::FuncAddr { func } = body.insts[inst.index()] {
                    taken[func.index()] = true;
                }
            }
        }
    }
    taken
}

fn propagate_args(module: &mut Module, address_taken: &[bool], dirty: &mut [bool]) -> bool {
    let n = module.funcs.len();
    let mut param_states: Vec<Vec<Lattice>> = Vec::with_capacity(n);
    let mut eligible = vec![false; n];
    for (idx, function) in module.funcs.iter().enumerate() {
        let Some(body) = &function.body else {
            param_states.push(Vec::new());
            continue;
        };
        if function.linkage != Linkage::Local
            || function.sig.variadic.is_some()
            || address_taken[idx]
            || crate::inline::is_stub(body)
            || body.layout.is_empty()
        {
            param_states.push(Vec::new());
            continue;
        }
        let params = &body.blocks[body.entry().index()].params;
        if params.is_empty() || params.len() != function.sig.params.len() {
            param_states.push(Vec::new());
            continue;
        }
        eligible[idx] = true;
        param_states.push(vec![Lattice::Unseen; params.len()]);
    }
    for function in &module.funcs {
        let Some(body) = &function.body else { continue };
        for &block in &body.layout {
            for &inst in &body.blocks[block.index()].insts {
                let (callee, args_list) = match body.insts[inst.index()] {
                    InstData::Call { callee, args } | InstData::TailCall { callee, args } | InstData::Invoke { callee, args, .. } => {
                        (callee, args)
                    }
                    _ => continue,
                };
                let Callee::Direct(target) = callee else { continue };
                let ti = target.index();
                if !eligible[ti] {
                    continue;
                }
                let args = body.list(args_list);
                let states = &mut param_states[ti];
                if args.len() != states.len() {
                    for s in states.iter_mut() {
                        *s = Lattice::Varying;
                    }
                    continue;
                }
                for (slot, &arg) in states.iter_mut().zip(args) {
                    if *slot != Lattice::Varying {
                        slot.meet(const_of(body, arg));
                    }
                }
            }
        }
    }
    let mut any = false;
    for (idx, function) in module.funcs.iter_mut().enumerate() {
        if !eligible[idx] {
            continue;
        }
        let states = &param_states[idx];
        if !states.iter().any(|s| matches!(s, Lattice::Const(_))) {
            continue;
        }
        let Some(body) = &mut function.body else { continue };
        let entry = body.entry();
        let params = body.blocks[entry.index()].params.clone();
        let mut repl = crate::util::Repl::new(body);
        let mut prepend: Vec<nanorust_ir::Inst> = Vec::new();
        for (&param, &state) in params.iter().zip(states) {
            let Lattice::Const(c) = state else { continue };
            let pty = body.value_type(param);
            if c.ty() != pty {
                continue;
            }
            let inst = body.make_inst(c.to_inst(), &[pty]);
            let val = body.inst_results(inst)[0];
            prepend.push(inst);
            repl.set(param, val);
        }
        if prepend.is_empty() {
            continue;
        }
        let mut used_any = false;
        for &block in &body.layout {
            for &inst in &body.blocks[block.index()].insts {
                body.for_each_arg(inst, |v| {
                    if repl.get(v) != v {
                        used_any = true;
                    }
                });
            }
        }
        if !used_any {
            continue;
        }
        repl.apply(body);
        let old = std::mem::take(&mut body.blocks[entry.index()].insts);
        prepend.extend(old);
        body.blocks[entry.index()].insts = prepend;
        dirty[idx] = true;
        any = true;
    }
    any
}

fn propagate_returns(module: &mut Module, dirty: &mut [bool]) -> bool {
    let n = module.funcs.len();
    let mut ret_consts: Vec<Vec<Option<ConstVal>>> = Vec::with_capacity(n);
    let mut any_const_fn = false;
    for function in &module.funcs {
        let Some(body) = &function.body else {
            ret_consts.push(Vec::new());
            continue;
        };
        let nret = function.sig.returns.len();
        if function.linkage != Linkage::Local || nret == 0 || crate::inline::is_stub(body) {
            ret_consts.push(Vec::new());
            continue;
        }
        let mut states = vec![Lattice::Unseen; nret];
        let mut has_ret = false;
        for &block in &body.layout {
            let Some(term) = body.terminator(block) else { continue };
            match body.insts[term.index()] {
                InstData::Return { args } => {
                    has_ret = true;
                    let vals = body.list(args);
                    if vals.len() != nret {
                        states.fill(Lattice::Varying);
                        break;
                    }
                    for (slot, &v) in states.iter_mut().zip(vals) {
                        if *slot != Lattice::Varying {
                            slot.meet(const_of(body, v));
                        }
                    }
                }
                InstData::TailCall { .. } => {
                    states.fill(Lattice::Varying);
                    break;
                }
                _ => {}
            }
        }
        if !has_ret || !states.iter().any(|s| matches!(s, Lattice::Const(_))) {
            ret_consts.push(Vec::new());
            continue;
        }
        any_const_fn = true;
        ret_consts.push(
            states
                .into_iter()
                .map(|s| match s {
                    Lattice::Const(c) => Some(c),
                    _ => None,
                })
                .collect(),
        );
    }
    if !any_const_fn {
        return false;
    }
    let mut any = false;
    for (idx, function) in module.funcs.iter_mut().enumerate() {
        let Some(body) = &mut function.body else { continue };
        if crate::inline::is_stub(body) {
            continue;
        }
        let mut pending: Vec<(nanorust_ir::Block, usize, Value, ConstVal, Type)> = Vec::new();
        for &block in &body.layout {
            let insts = &body.blocks[block.index()].insts;
            for (pos, &inst) in insts.iter().enumerate() {
                let (callee, is_invoke, normal_block) = match body.insts[inst.index()] {
                    InstData::Call { callee, .. } => (callee, false, block),
                    InstData::Invoke { callee, normal, .. } => (callee, true, body.block_call(normal).block),
                    _ => continue,
                };
                let Callee::Direct(target) = callee else { continue };
                let rcs = &ret_consts[target.index()];
                if rcs.is_empty() {
                    continue;
                }
                let results = body.inst_results(inst);
                if results.len() != rcs.len() {
                    continue;
                }
                for (&res, rc) in results.iter().zip(rcs) {
                    let Some(c) = *rc else { continue };
                    let rty = body.value_type(res);
                    if c.ty() != rty {
                        continue;
                    }
                    let (iblock, ipos) = if is_invoke { (normal_block, 0) } else { (block, pos + 1) };
                    pending.push((iblock, ipos, res, c, rty));
                }
            }
        }
        if pending.is_empty() {
            continue;
        }
        let mut repl = crate::util::Repl::new(body);
        let mut inserts: Vec<(nanorust_ir::Block, usize, nanorust_ir::Inst)> = Vec::with_capacity(pending.len());
        for (iblock, ipos, res, c, rty) in pending {
            let cinst = body.make_inst(c.to_inst(), &[rty]);
            let cval = body.inst_results(cinst)[0];
            inserts.push((iblock, ipos, cinst));
            repl.set(res, cval);
        }
        if inserts.is_empty() {
            continue;
        }
        let mut used_any = false;
        for &block in &body.layout {
            for &inst in &body.blocks[block.index()].insts {
                body.for_each_arg(inst, |v| {
                    if repl.get(v) != v {
                        used_any = true;
                    }
                });
            }
        }
        if !used_any {
            continue;
        }
        repl.apply(body);
        inserts.sort_by(|a, b| a.0.cmp(&b.0).then(b.1.cmp(&a.1)));
        for (block, pos, cinst) in inserts {
            let insts = &mut body.blocks[block.index()].insts;
            let at = pos.min(insts.len());
            insts.insert(at, cinst);
        }
        dirty[idx] = true;
        any = true;
    }
    any
}

pub fn run(module: &mut Module) -> bool {
    let address_taken = collect_address_taken(module);
    let mut any_total = false;
    for _ in 0..2 {
        let mut dirty = vec![false; module.funcs.len()];
        let mut changed = propagate_args(module, &address_taken, &mut dirty);
        changed |= propagate_returns(module, &mut dirty);
        if !changed {
            break;
        }
        any_total = true;
        for idx in 0..module.funcs.len() {
            if !dirty[idx] {
                continue;
            }
            let Some(mut body) = module.funcs[idx].body.take() else { continue };
            let noalias = crate::noalias_params(module, FuncId::new(idx));
            crate::fold::run(module, &mut body);
            crate::cfgopt::run_with_facts(module, &mut body, &noalias);
            crate::dce::run(&mut body);
            crate::compact::run(&mut body);
            module.funcs[idx].body = Some(body);
        }
    }
    any_total
}
