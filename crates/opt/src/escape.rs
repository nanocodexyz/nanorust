use crate::alias::{
    AllocKind, Root, alloc_kind, is_alloc_shim_marker, is_c_free_func, is_dealloc_func, is_realloc_func, is_rust_dealloc_func,
    is_safe_escape_nocapture_import, root_of,
};
use crate::cfg::{Cfg, borrow_cfg, for_each_successor, for_each_successor_block};
use crate::util::{def_data, iconst_of, remove_unreachable};
use nanorust_ir::{
    BinaryOp, Block, BlockCall, Body, Callee, CastOp, Inst, InstData, IntCC, Linkage, Module, ParamKind, StackSlot, Type, Value, ValueDef,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub const ALLOC_SIZE_BYTES_MAX: u32 = 8192;
pub const ALLOC_ALIGN_BYTES_MAX: u32 = 64;
pub const FUNC_PROMOTED_BYTES_MAX: u32 = 32768;
const ESCAPE_ROUNDS_MAX: usize = 4;
const SENTINEL_MAX: u128 = 4096;
const NOCAPTURE_ITERS_MAX: usize = 32;

#[derive(Clone, Default)]
pub struct EscapeNocapture {
    pub shallow: Vec<u64>,
    pub deep_readonly: Vec<u64>,
    pub(crate) func_flags: Vec<u8>,
    pub(crate) has_any_alloc: bool,
    pub(crate) has_any_shim: bool,
}

impl EscapeNocapture {
    pub fn from_shallow(shallow: &[u64]) -> Self {
        Self {
            shallow: shallow.to_vec(),
            deep_readonly: Vec::new(),
            func_flags: Vec::new(),
            has_any_alloc: true,
            has_any_shim: true,
        }
    }

    pub(crate) fn has_alloc_call_fast(&self, module: &Module, body: &Body) -> bool {
        if !self.has_any_alloc {
            return false;
        }
        if self.func_flags.len() == module.funcs.len() {
            for &block in &body.layout {
                for &inst in &body.blocks[block].insts {
                    let callee = match body.insts[inst] {
                        InstData::Call {
                            callee: Callee::Direct(f), ..
                        }
                        | InstData::Invoke {
                            callee: Callee::Direct(f), ..
                        } => f,
                        _ => continue,
                    };
                    if (self.func_flags[callee.index()] & 1) != 0 {
                        return true;
                    }
                }
            }
            return false;
        }
        has_alloc_call(module, body)
    }
}

fn local_slot_of(body: &Body, v: Value) -> Option<u32> {
    match root_of(body, v, 0).0 {
        Root::Slot(s) => Some(s),
        _ => None,
    }
}

fn compute_local_slot_escaped(body: &Body, escaped: &mut Vec<bool>) {
    escaped.clear();
    escaped.resize(body.slots.len(), false);
    if body.slots.is_empty() {
        return;
    }
    for &block in &body.layout {
        for &inst in &body.blocks[block].insts {
            let data = body.insts[inst];
            match data {
                InstData::StackAddr { .. }
                | InstData::Load { .. }
                | InstData::AtomicLoad { .. }
                | InstData::Icmp { .. }
                | InstData::Jump { .. } => {}
                InstData::Store { args, .. } => {
                    if let Some(s) = local_slot_of(body, args[0]) {
                        escaped[s as usize] = true;
                    }
                }
                InstData::AtomicStore { args, .. } => {
                    if let Some(s) = local_slot_of(body, args[0]) {
                        escaped[s as usize] = true;
                    }
                }
                InstData::AtomicRmw { args, .. } => {
                    if let Some(s) = local_slot_of(body, args[1]) {
                        escaped[s as usize] = true;
                    }
                }
                InstData::AtomicCas { args, .. } => {
                    if let Some(s) = local_slot_of(body, args[2]) {
                        escaped[s as usize] = true;
                    }
                }
                InstData::Memcpy { args } | InstData::Memmove { args } => {
                    if let Some(s) = local_slot_of(body, args[2]) {
                        escaped[s as usize] = true;
                    }
                }
                InstData::Memset { args } => {
                    if let Some(s) = local_slot_of(body, args[1]) {
                        escaped[s as usize] = true;
                    }
                    if let Some(s) = local_slot_of(body, args[2]) {
                        escaped[s as usize] = true;
                    }
                }
                InstData::Binary {
                    op: BinaryOp::Iadd | BinaryOp::Isub,
                    args,
                } => {
                    let res = body.inst_results(inst)[0];
                    if body.value_type(res) != Type::Ptr {
                        for &arg in &args {
                            if let Some(s) = local_slot_of(body, arg) {
                                escaped[s as usize] = true;
                            }
                        }
                    }
                }
                InstData::Cast {
                    op: CastOp::Bitcast,
                    to: Type::Ptr,
                    ..
                } => {}
                _ => {
                    body.for_each_arg(inst, |arg| {
                        if let Some(s) = local_slot_of(body, arg) {
                            escaped[s as usize] = true;
                        }
                    });
                    if data.is_terminator() {
                        for_each_successor(body, inst, |call| {
                            for &arg in body.block_call_args(call) {
                                if let Some(s) = local_slot_of(body, arg) {
                                    escaped[s as usize] = true;
                                }
                            }
                        });
                    }
                }
            }
        }
    }
}

pub fn compute_escape_nocapture(module: &Module, ext_nocapture: &[u64]) -> EscapeNocapture {
    let count = module.funcs.len();
    let mut func_flags = vec![0u8; count];
    let mut has_any_alloc = false;
    let mut has_any_shim = false;
    for (idx, func) in module.funcs.iter().enumerate() {
        let mut fl = 0u8;
        if alloc_kind(module, nanorust_ir::FuncId::new(idx)).is_some() {
            fl |= 1;
            has_any_alloc = true;
        }
        if func.sig.returns.is_empty() && is_alloc_shim_marker(&func.name) {
            fl |= 2;
            has_any_shim = true;
        }
        func_flags[idx] = fl;
    }
    if !has_any_alloc {
        return EscapeNocapture {
            shallow: Vec::new(),
            deep_readonly: Vec::new(),
            func_flags,
            has_any_alloc: false,
            has_any_shim,
        };
    }
    let mut shallow: Vec<u64> = vec![0; count];
    let mut deep_readonly: Vec<u64> = vec![0; count];
    let mut deps_shallow: Vec<(u32, u64, u32, u8)> = Vec::new();
    let mut deps_deep_shallow: Vec<(u32, u64, u32, u8)> = Vec::new();
    let mut deps_deep_deep: Vec<(u32, u64, u32, u8)> = Vec::new();
    let mut p_derived: Vec<u64> = Vec::new();
    let mut l_derived: Vec<u64> = Vec::new();
    let mut slot_escaped: Vec<bool> = Vec::new();
    let mut slot_p: Vec<u64> = Vec::new();
    let mut slot_l: Vec<u64> = Vec::new();

    for (idx, func) in module.funcs.iter().enumerate() {
        let fid = nanorust_ir::FuncId::new(idx);
        let Some(body) = &func.body else {
            if is_dealloc_func(module, fid) || is_realloc_func(module, fid) {
                continue;
            }
            let safe_import = func.linkage == Linkage::Import && is_safe_escape_nocapture_import(&func.name);
            let ext = ext_nocapture.get(idx).copied().unwrap_or(0);
            let mut mask = 0u64;
            for (p, param) in func.sig.params.iter().enumerate() {
                let sret = matches!(param.kind, ParamKind::Sret);
                if p < 64 && param.ty == Type::Ptr && (safe_import || sret || ((ext >> p) & 1) != 0) {
                    mask |= 1u64 << p;
                }
            }
            shallow[idx] = mask;
            continue;
        };

        let entry = body.entry();
        let mut init_mask = 0u64;
        p_derived.clear();
        p_derived.resize(body.values.len(), 0);
        l_derived.clear();
        l_derived.resize(body.values.len(), 0);
        for (p, &val) in body.blocks[entry].params.iter().enumerate() {
            if p < 64 && body.value_type(val) == Type::Ptr {
                let bit = 1u64 << p;
                p_derived[val.index()] = bit;
                init_mask |= bit;
            }
        }
        if init_mask == 0 {
            continue;
        }

        compute_local_slot_escaped(body, &mut slot_escaped);
        slot_p.clear();
        slot_p.resize(body.slots.len(), 0);
        slot_l.clear();
        slot_l.resize(body.slots.len(), 0);

        let mut converged = false;
        for iter in 0..NOCAPTURE_ITERS_MAX {
            let mut grew_inst = false;
            let mut grew_param = false;
            for &block in &body.layout {
                for &inst in &body.blocks[block].insts {
                    let data = body.insts[inst];
                    match data {
                        InstData::Binary { op, args } => {
                            let res = body.inst_results(inst)[0];
                            let rty = body.value_type(res);
                            if matches!(op, BinaryOp::Iadd | BinaryOp::Isub) && matches!(rty, Type::Ptr | Type::I64) {
                                let p0 = p_derived[args[0].index()];
                                let p1 = p_derived[args[1].index()];
                                let is_sub = op == BinaryOp::Isub;
                                if !(is_sub && p0 != 0 && p0 == p1 && p0.is_power_of_two()) {
                                    let pm = p0 | p1;
                                    if (p_derived[res.index()] | pm) != p_derived[res.index()] {
                                        p_derived[res.index()] |= pm;
                                        grew_inst = true;
                                    }
                                }
                            }
                            let l0 = l_derived[args[0].index()];
                            let l1 = l_derived[args[1].index()];
                            let is_sub = op == BinaryOp::Isub;
                            if !(is_sub && l0 != 0 && l0 == l1 && l0.is_power_of_two()) {
                                let lm = l0 | l1;
                                if (l_derived[res.index()] | lm) != l_derived[res.index()] {
                                    l_derived[res.index()] |= lm;
                                    grew_inst = true;
                                }
                            }
                        }
                        InstData::Cast { op, to, arg } => {
                            let res = body.inst_results(inst)[0];
                            if op == CastOp::Bitcast && matches!(to, Type::Ptr | Type::I64) {
                                let pm = p_derived[arg.index()];
                                if (p_derived[res.index()] | pm) != p_derived[res.index()] {
                                    p_derived[res.index()] |= pm;
                                    grew_inst = true;
                                }
                            }
                            let lm = l_derived[arg.index()];
                            if (l_derived[res.index()] | lm) != l_derived[res.index()] {
                                l_derived[res.index()] |= lm;
                                grew_inst = true;
                            }
                        }
                        InstData::Select { args } => {
                            let res = body.inst_results(inst)[0];
                            if matches!(body.value_type(res), Type::Ptr | Type::I64) {
                                let pm = p_derived[args[1].index()] | p_derived[args[2].index()];
                                if (p_derived[res.index()] | pm) != p_derived[res.index()] {
                                    p_derived[res.index()] |= pm;
                                    grew_inst = true;
                                }
                            }
                            let lm = l_derived[args[1].index()] | l_derived[args[2].index()];
                            if (l_derived[res.index()] | lm) != l_derived[res.index()] {
                                l_derived[res.index()] |= lm;
                                grew_inst = true;
                            }
                        }
                        InstData::Store { args, .. } => {
                            if let Some(s) = local_slot_of(body, args[1])
                                && !slot_escaped[s as usize]
                            {
                                let pm = p_derived[args[0].index()];
                                if (slot_p[s as usize] | pm) != slot_p[s as usize] {
                                    slot_p[s as usize] |= pm;
                                    grew_param = true;
                                }
                                let lm = l_derived[args[0].index()];
                                if (slot_l[s as usize] | lm) != slot_l[s as usize] {
                                    slot_l[s as usize] |= lm;
                                    grew_param = true;
                                }
                            }
                        }
                        InstData::Load { addr, .. } | InstData::AtomicLoad { addr, .. } => {
                            let res = body.inst_results(inst)[0];
                            if let Some(s) = local_slot_of(body, addr)
                                && !slot_escaped[s as usize]
                            {
                                let pm = slot_p[s as usize];
                                if (p_derived[res.index()] | pm) != p_derived[res.index()] {
                                    p_derived[res.index()] |= pm;
                                    grew_inst = true;
                                }
                                let lm = slot_l[s as usize];
                                if (l_derived[res.index()] | lm) != l_derived[res.index()] {
                                    l_derived[res.index()] |= lm;
                                    grew_inst = true;
                                }
                            }
                            let ap = p_derived[addr.index()];
                            if ap != 0 && (l_derived[res.index()] | ap) != l_derived[res.index()] {
                                l_derived[res.index()] |= ap;
                                grew_inst = true;
                            }
                        }
                        InstData::Memcpy { args } | InstData::Memmove { args } => {
                            if let Some(dst_s) = local_slot_of(body, args[0])
                                && !slot_escaped[dst_s as usize]
                            {
                                if let Some(src_s) = local_slot_of(body, args[1])
                                    && !slot_escaped[src_s as usize]
                                {
                                    let pm = slot_p[src_s as usize];
                                    if (slot_p[dst_s as usize] | pm) != slot_p[dst_s as usize] {
                                        slot_p[dst_s as usize] |= pm;
                                        grew_param = true;
                                    }
                                    let lm = slot_l[src_s as usize];
                                    if (slot_l[dst_s as usize] | lm) != slot_l[dst_s as usize] {
                                        slot_l[dst_s as usize] |= lm;
                                        grew_param = true;
                                    }
                                }
                                let sp = p_derived[args[1].index()];
                                if sp != 0 && (slot_l[dst_s as usize] | sp) != slot_l[dst_s as usize] {
                                    slot_l[dst_s as usize] |= sp;
                                    grew_param = true;
                                }
                            }
                        }
                        InstData::Jump { .. } | InstData::Brif { .. } | InstData::Switch { .. } | InstData::Invoke { .. } => {
                            for_each_successor(body, inst, |call| {
                                let target = body.block_call(call).block;
                                let params = &body.blocks[target].params;
                                let cargs = body.block_call_args(call);
                                for (&arg, &param) in cargs.iter().zip(params.iter()) {
                                    if matches!(body.value_type(param), Type::Ptr | Type::I64) {
                                        let pm = p_derived[arg.index()];
                                        if (p_derived[param.index()] | pm) != p_derived[param.index()] {
                                            p_derived[param.index()] |= pm;
                                            grew_param = true;
                                        }
                                    }
                                    let lm = l_derived[arg.index()];
                                    if (l_derived[param.index()] | lm) != l_derived[param.index()] {
                                        l_derived[param.index()] |= lm;
                                        grew_param = true;
                                    }
                                }
                            });
                        }
                        _ => {}
                    }
                }
            }
            if !grew_param && (iter > 0 || body.layout.len() <= 1 || !grew_inst) {
                converged = true;
                break;
            }
        }
        if !converged {
            continue;
        }

        let mut bad_shallow = 0u64;
        let mut bad_deep = 0u64;
        for &block in &body.layout {
            for &inst in &body.blocks[block].insts {
                let data = body.insts[inst];
                match data {
                    InstData::Load { .. } | InstData::AtomicLoad { .. } | InstData::Icmp { .. } | InstData::Jump { .. } => {}
                    InstData::Brif { cond, .. } => {
                        if body.value_type(cond) != Type::Ptr {
                            bad_shallow |= p_derived[cond.index()];
                            bad_deep |= l_derived[cond.index()];
                        }
                    }
                    InstData::Switch { arg, .. } => {
                        bad_shallow |= p_derived[arg.index()];
                        bad_deep |= l_derived[arg.index()];
                    }
                    InstData::Store { args, .. } => {
                        bad_deep |= p_derived[args[1].index()];
                        let local_dst = local_slot_of(body, args[1]).is_some_and(|s| !slot_escaped[s as usize]);
                        if !local_dst {
                            bad_shallow |= p_derived[args[0].index()];
                            bad_deep |= l_derived[args[0].index()];
                        }
                    }
                    InstData::AtomicStore { args, .. } => {
                        bad_deep |= p_derived[args[1].index()];
                        bad_shallow |= p_derived[args[0].index()];
                        bad_deep |= l_derived[args[0].index()];
                    }
                    InstData::AtomicRmw { args, .. } => {
                        bad_deep |= p_derived[args[0].index()];
                        bad_shallow |= p_derived[args[1].index()];
                        bad_deep |= l_derived[args[1].index()];
                    }
                    InstData::AtomicCas { args, .. } => {
                        bad_deep |= p_derived[args[0].index()];
                        bad_shallow |= p_derived[args[2].index()];
                        bad_deep |= l_derived[args[2].index()];
                    }
                    InstData::Memcpy { args } | InstData::Memmove { args } => {
                        bad_shallow |= p_derived[args[2].index()];
                        bad_deep |= l_derived[args[2].index()];
                        bad_deep |= p_derived[args[0].index()];
                        let local_dst = local_slot_of(body, args[0]).is_some_and(|s| !slot_escaped[s as usize]);
                        if !local_dst {
                            bad_deep |= p_derived[args[1].index()];
                            if let Some(src_s) = local_slot_of(body, args[1])
                                && !slot_escaped[src_s as usize]
                            {
                                bad_shallow |= slot_p[src_s as usize];
                                bad_deep |= slot_l[src_s as usize];
                            }
                        }
                    }
                    InstData::Memset { args } => {
                        bad_deep |= p_derived[args[0].index()];
                        bad_shallow |= p_derived[args[1].index()] | p_derived[args[2].index()];
                        bad_deep |= l_derived[args[1].index()] | l_derived[args[2].index()];
                    }
                    InstData::Binary { op, args } => {
                        let res = body.inst_results(inst)[0];
                        let rty = body.value_type(res);
                        let p0 = p_derived[args[0].index()];
                        let p1 = p_derived[args[1].index()];
                        if p0 != 0 || p1 != 0 {
                            let is_sub = op == BinaryOp::Isub;
                            let p_diff_ok = is_sub && p0 != 0 && p0 == p1 && p0.is_power_of_two();
                            let ok_op = matches!(op, BinaryOp::Iadd | BinaryOp::Isub);
                            if !p_diff_ok
                                && (!ok_op || !matches!(rty, Type::Ptr | Type::I64) || (p0 != 0 && p1 != 0) || (is_sub && p1 != 0))
                            {
                                bad_shallow |= p0 | p1;
                            }
                        }
                    }
                    InstData::Cast { op, to, arg } => {
                        if !(op == CastOp::Bitcast && matches!(to, Type::Ptr | Type::I64)) {
                            bad_shallow |= p_derived[arg.index()];
                        }
                    }
                    InstData::Select { args } => {
                        let res = body.inst_results(inst)[0];
                        bad_shallow |= p_derived[args[0].index()];
                        bad_deep |= l_derived[args[0].index()];
                        if !matches!(body.value_type(res), Type::Ptr | Type::I64) {
                            bad_shallow |= p_derived[args[1].index()] | p_derived[args[2].index()];
                        }
                    }
                    InstData::Call {
                        callee: Callee::Direct(cid),
                        args,
                    }
                    | InstData::TailCall {
                        callee: Callee::Direct(cid),
                        args,
                    }
                    | InstData::Invoke {
                        callee: Callee::Direct(cid),
                        args,
                        ..
                    } => {
                        let unsafe_alloc = is_dealloc_func(module, cid) || is_realloc_func(module, cid);
                        for (arg_idx, &arg) in body.list(args).iter().enumerate() {
                            let pm = p_derived[arg.index()];
                            if pm != 0 {
                                if unsafe_alloc || arg_idx >= 64 {
                                    bad_shallow |= pm;
                                    bad_deep |= pm;
                                } else {
                                    deps_shallow.push((idx as u32, pm, cid.index() as u32, arg_idx as u8));
                                    deps_deep_deep.push((idx as u32, pm, cid.index() as u32, arg_idx as u8));
                                }
                            }
                            let lm = l_derived[arg.index()];
                            if lm != 0 {
                                if unsafe_alloc || arg_idx >= 64 {
                                    bad_deep |= lm;
                                } else {
                                    deps_deep_shallow.push((idx as u32, lm, cid.index() as u32, arg_idx as u8));
                                }
                            }
                        }
                    }
                    _ => {
                        body.for_each_arg(inst, |value| {
                            bad_shallow |= p_derived[value.index()];
                            bad_deep |= l_derived[value.index()];
                        });
                    }
                }
            }
        }
        shallow[idx] = init_mask & !bad_shallow;
        deep_readonly[idx] = init_mask & !bad_shallow & !bad_deep;
    }

    loop {
        let mut changed = false;
        for &(caller, caller_mask, callee, callee_param) in &deps_shallow {
            let cur = shallow[caller as usize];
            if (cur & caller_mask) == 0 {
                continue;
            }
            if ((shallow[callee as usize] >> callee_param) & 1) == 0 {
                shallow[caller as usize] = cur & !caller_mask;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    for i in 0..count {
        deep_readonly[i] &= shallow[i];
    }

    loop {
        let mut changed = false;
        for &(caller, caller_mask, callee, callee_param) in &deps_deep_shallow {
            let cur = deep_readonly[caller as usize];
            if (cur & caller_mask) == 0 {
                continue;
            }
            if ((shallow[callee as usize] >> callee_param) & 1) == 0 {
                deep_readonly[caller as usize] = cur & !caller_mask;
                changed = true;
            }
        }
        for &(caller, caller_mask, callee, callee_param) in &deps_deep_deep {
            let cur = deep_readonly[caller as usize];
            if (cur & caller_mask) == 0 {
                continue;
            }
            if ((deep_readonly[callee as usize] >> callee_param) & 1) == 0 {
                deep_readonly[caller as usize] = cur & !caller_mask;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    EscapeNocapture {
        shallow,
        deep_readonly,
        func_flags,
        has_any_alloc,
        has_any_shim,
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum DerivedKind {
    None,
    BasePtr,
    BaseInt,
    MaybeBasePtr,
    MaybeBaseInt,
    OffsetPtr,
    OffsetInt,
}

impl DerivedKind {
    fn is_some(self) -> bool {
        self != DerivedKind::None
    }

    fn is_exact_base(self) -> bool {
        matches!(self, DerivedKind::BasePtr | DerivedKind::BaseInt)
    }

    fn is_base_any(self) -> bool {
        matches!(
            self,
            DerivedKind::BasePtr | DerivedKind::BaseInt | DerivedKind::MaybeBasePtr | DerivedKind::MaybeBaseInt
        )
    }

    fn is_dealloc_base(self) -> bool {
        matches!(self, DerivedKind::BasePtr | DerivedKind::MaybeBasePtr)
    }

    fn is_ptr(self) -> bool {
        matches!(self, DerivedKind::BasePtr | DerivedKind::MaybeBasePtr | DerivedKind::OffsetPtr)
    }

    fn as_maybe_base(self) -> DerivedKind {
        match self {
            DerivedKind::BasePtr => DerivedKind::MaybeBasePtr,
            DerivedKind::BaseInt => DerivedKind::MaybeBaseInt,
            other => other,
        }
    }

    fn as_offset(self) -> DerivedKind {
        match self {
            DerivedKind::BasePtr | DerivedKind::MaybeBasePtr | DerivedKind::OffsetPtr => DerivedKind::OffsetPtr,
            DerivedKind::BaseInt | DerivedKind::MaybeBaseInt | DerivedKind::OffsetInt => DerivedKind::OffsetInt,
            DerivedKind::None => DerivedKind::None,
        }
    }

    fn join(self, other: DerivedKind) -> DerivedKind {
        match (self, other) {
            (DerivedKind::None, x) | (x, DerivedKind::None) => x,
            (a, b) if a == b => a,
            (DerivedKind::BasePtr, DerivedKind::MaybeBasePtr) | (DerivedKind::MaybeBasePtr, DerivedKind::BasePtr) => {
                DerivedKind::MaybeBasePtr
            }
            (DerivedKind::BaseInt, DerivedKind::MaybeBaseInt) | (DerivedKind::MaybeBaseInt, DerivedKind::BaseInt) => {
                DerivedKind::MaybeBaseInt
            }
            (a, b) if a.is_ptr() && b.is_ptr() => DerivedKind::OffsetPtr,
            (a, b) if !a.is_ptr() && !b.is_ptr() => DerivedKind::OffsetInt,
            _ => other,
        }
    }

    fn for_type(self, ty: Type) -> DerivedKind {
        match (self, ty) {
            (DerivedKind::None, _) => DerivedKind::None,
            (DerivedKind::BasePtr | DerivedKind::BaseInt, Type::Ptr) => DerivedKind::BasePtr,
            (DerivedKind::BasePtr | DerivedKind::BaseInt, Type::I64) => DerivedKind::BaseInt,
            (DerivedKind::MaybeBasePtr | DerivedKind::MaybeBaseInt, Type::Ptr) => DerivedKind::MaybeBasePtr,
            (DerivedKind::MaybeBasePtr | DerivedKind::MaybeBaseInt, Type::I64) => DerivedKind::MaybeBaseInt,
            (DerivedKind::OffsetPtr | DerivedKind::OffsetInt, Type::Ptr) => DerivedKind::OffsetPtr,
            (DerivedKind::OffsetPtr | DerivedKind::OffsetInt, Type::I64) => DerivedKind::OffsetInt,
            _ => DerivedKind::None,
        }
    }
}

#[derive(Clone, Copy)]
struct UseSite {
    inst: Inst,
    block: Block,
    pos: u32,
}

struct UseGraph {
    start: Vec<u32>,
    sites: Vec<UseSite>,
    inst_loc: Vec<(Block, u32)>,
    incoming: Vec<Vec<BlockCall>>,
    slot_addrs: Vec<Vec<(Value, Block, u32)>>,
    counts: Vec<u32>,
    seen_val: Vec<u32>,
    fill: Vec<u32>,
}

impl UseGraph {
    const fn empty() -> Self {
        Self {
            start: Vec::new(),
            sites: Vec::new(),
            inst_loc: Vec::new(),
            incoming: Vec::new(),
            slot_addrs: Vec::new(),
            counts: Vec::new(),
            seen_val: Vec::new(),
            fill: Vec::new(),
        }
    }

    fn rebuild(&mut self, body: &Body, cfg: &Cfg) {
        let vcount = body.values.len();
        let icount = body.insts.len();
        let bcount = body.blocks.len();
        let scount = body.slots.len();
        self.counts.clear();
        self.counts.resize(vcount, 0);
        self.inst_loc.clear();
        self.inst_loc.resize(icount, (Block(u32::MAX), 0u32));
        if self.incoming.len() < bcount {
            self.incoming.resize_with(bcount, Vec::new);
        }
        for v in &mut self.incoming[..bcount] {
            v.clear();
        }
        if self.slot_addrs.len() < scount {
            self.slot_addrs.resize_with(scount, Vec::new);
        }
        for v in &mut self.slot_addrs[..scount] {
            v.clear();
        }
        self.seen_val.clear();
        self.seen_val.resize(vcount, 0);
        let mut stamp = 0u32;
        for &block in &cfg.rpo {
            let insts = &body.blocks[block].insts;
            for (pos, &inst) in insts.iter().enumerate() {
                self.inst_loc[inst.index()] = (block, pos as u32);
                let data = body.insts[inst];
                if let InstData::StackAddr { slot, .. } = data
                    && let Some(&res) = body.inst_results(inst).first()
                {
                    self.slot_addrs[slot.index()].push((res, block, pos as u32));
                }
                stamp = stamp.wrapping_add(1);
                if stamp == 0 {
                    self.seen_val.fill(0);
                    stamp = 1;
                }
                body.for_each_arg(inst, |v| {
                    let vi = v.index();
                    if self.seen_val[vi] != stamp {
                        self.seen_val[vi] = stamp;
                        self.counts[vi] += 1;
                    }
                });
                if data.is_terminator() {
                    for_each_successor(body, inst, |call| {
                        let target = body.block_call(call).block;
                        self.incoming[target.index()].push(call);
                        for &v in body.block_call_args(call) {
                            let vi = v.index();
                            if self.seen_val[vi] != stamp {
                                self.seen_val[vi] = stamp;
                                self.counts[vi] += 1;
                            }
                        }
                    });
                }
            }
        }
        self.start.clear();
        self.start.resize(vcount + 1, 0);
        for i in 0..vcount {
            self.start[i + 1] = self.start[i] + self.counts[i];
        }
        self.fill.clear();
        self.fill.extend_from_slice(&self.start);
        self.sites.clear();
        self.sites.resize(
            self.start[vcount] as usize,
            UseSite {
                inst: Inst(0),
                block: Block(0),
                pos: 0,
            },
        );
        self.seen_val.fill(0);
        stamp = 0;
        for &block in &cfg.rpo {
            let insts = &body.blocks[block].insts;
            for (pos, &inst) in insts.iter().enumerate() {
                let data = body.insts[inst];
                let site = UseSite {
                    inst,
                    block,
                    pos: pos as u32,
                };
                stamp = stamp.wrapping_add(1);
                if stamp == 0 {
                    self.seen_val.fill(0);
                    stamp = 1;
                }
                body.for_each_arg(inst, |v| {
                    let vi = v.index();
                    if self.seen_val[vi] != stamp {
                        self.seen_val[vi] = stamp;
                        let idx = self.fill[vi] as usize;
                        self.sites[idx] = site;
                        self.fill[vi] += 1;
                    }
                });
                if data.is_terminator() {
                    for_each_successor(body, inst, |call| {
                        for &v in body.block_call_args(call) {
                            let vi = v.index();
                            if self.seen_val[vi] != stamp {
                                self.seen_val[vi] = stamp;
                                let idx = self.fill[vi] as usize;
                                self.sites[idx] = site;
                                self.fill[vi] += 1;
                            }
                        }
                    });
                }
            }
        }
    }

    fn uses(&self, v: Value) -> &[UseSite] {
        let s = self.start[v.index()] as usize;
        let e = self.start[v.index() + 1] as usize;
        &self.sites[s..e]
    }
}

struct TrackedSlot {
    kind: DerivedKind,
    has_zero_memset: bool,
    stores: Vec<(Block, u32, Value)>,
    loads: Vec<(Block, u32, Value)>,
    copy_outs: Vec<(u32, i64)>,
    copy_ins: Vec<(u32, i64)>,
}

struct PromotionPlan {
    alloc_inst: Inst,
    alloc_block: Block,
    size: u32,
    align: u32,
    zeroed: bool,
    dealloc_insts: BTreeSet<Inst>,
    null_brifs: BTreeSet<Inst>,
    null_icmps: BTreeMap<Inst, bool>,
}

fn const_val_of(body: &Body, v: Value) -> Option<u128> {
    if let Some(c) = iconst_of(body, v) {
        return Some(c);
    }
    if let Some(InstData::Cast {
        op: CastOp::Bitcast, arg, ..
    }) = def_data(body, v)
    {
        return iconst_of(body, arg);
    }
    None
}

fn is_zero_value(body: &Body, v: Value) -> bool {
    const_val_of(body, v) == Some(0)
}

fn is_const_sentinel(body: &Body, v: Value) -> bool {
    const_val_of(body, v).is_some_and(|c| c <= SENTINEL_MAX)
}

fn strictly_precedes(cfg: &Cfg, a_block: Block, a_pos: u32, b_block: Block, b_pos: u32) -> bool {
    (a_block == b_block && a_pos < b_pos) || (a_block != b_block && cfg.dominates(a_block, b_block))
}

fn block_in_cycle(body: &Body, start: Block) -> bool {
    let mut visited = vec![false; body.blocks.len()];
    let mut stack = Vec::new();
    for_each_successor_block(body, start, |succ| {
        if !visited[succ.index()] {
            visited[succ.index()] = true;
            stack.push(succ);
        }
    });
    while let Some(b) = stack.pop() {
        if b == start {
            return true;
        }
        for_each_successor_block(body, b, |succ| {
            if !visited[succ.index()] {
                visited[succ.index()] = true;
                stack.push(succ);
            }
        });
    }
    false
}

fn extract_alloc_layout(body: &Body, kind: AllocKind, args: &[Value]) -> Option<(u32, u32, bool)> {
    match kind {
        AllocKind::RustAlloc | AllocKind::RustAllocZeroed => {
            if args.len() != 2 {
                return None;
            }
            let size = u32::try_from(iconst_of(body, args[0])?).ok()?;
            let align = u32::try_from(iconst_of(body, args[1])?).ok()?;
            if size == 0 || size > ALLOC_SIZE_BYTES_MAX || !align.is_power_of_two() || align > ALLOC_ALIGN_BYTES_MAX {
                return None;
            }
            Some((size, align, kind == AllocKind::RustAllocZeroed))
        }
        AllocKind::Malloc => {
            if args.len() != 1 {
                return None;
            }
            let size = u32::try_from(iconst_of(body, args[0])?).ok()?;
            if size == 0 || size > ALLOC_SIZE_BYTES_MAX {
                return None;
            }
            Some((size, 16, false))
        }
        AllocKind::Calloc => {
            if args.len() != 2 {
                return None;
            }
            let count = iconst_of(body, args[0])?;
            let elem = iconst_of(body, args[1])?;
            let total = count.checked_mul(elem)?;
            let size = u32::try_from(total).ok()?;
            if size == 0 || size > ALLOC_SIZE_BYTES_MAX {
                return None;
            }
            Some((size, 16, true))
        }
    }
}

fn matches_dealloc(module: &Module, kind: AllocKind, callee: nanorust_ir::FuncId) -> bool {
    match kind {
        AllocKind::RustAlloc | AllocKind::RustAllocZeroed => is_rust_dealloc_func(module, callee),
        AllocKind::Malloc | AllocKind::Calloc => is_c_free_func(module, callee),
    }
}

fn ranges_overlap(a_start: i64, a_len: u64, b_start: i64, b_len: u64) -> bool {
    let a_end = i128::from(a_start) + i128::from(a_len);
    let b_end = i128::from(b_start) + i128::from(b_len);
    i128::from(a_start) < b_end && i128::from(b_start) < a_end
}

fn range_contains(outer_start: i64, outer_len: u64, inner_start: i64, inner_len: u64) -> bool {
    let outer_end = i128::from(outer_start) + i128::from(outer_len);
    let inner_end = i128::from(inner_start) + i128::from(inner_len);
    i128::from(outer_start) <= i128::from(inner_start) && inner_end <= outer_end
}

fn validate_tracked_slot(
    module: &Module,
    body: &Body,
    graph: &UseGraph,
    nocapture: &EscapeNocapture,
    slot: u32,
    byte_off: i64,
) -> Option<TrackedSlot> {
    let info = body.slots.get(StackSlot::new(slot as usize))?;
    if byte_off < 0 || u64::try_from(byte_off).ok()?.checked_add(8)? > u64::from(info.size) {
        return None;
    }
    let mut slot_vals: Vec<bool> = vec![false; body.values.len()];
    let mut work: VecDeque<Value> = VecDeque::new();
    for &(v, _, _) in &graph.slot_addrs[slot as usize] {
        if !slot_vals[v.index()] {
            slot_vals[v.index()] = true;
            work.push_back(v);
        }
    }
    let mut stores: Vec<(Block, u32, Value)> = Vec::new();
    let mut loads: Vec<(Block, u32, Value)> = Vec::new();
    let mut copy_outs: Vec<(u32, i64)> = Vec::new();
    let mut copy_ins: Vec<(u32, i64)> = Vec::new();
    let mut has_zero_memset = false;
    while let Some(sv) = work.pop_front() {
        for &site in graph.uses(sv) {
            let data = body.insts[site.inst];
            match data {
                InstData::Binary {
                    op: BinaryOp::Iadd | BinaryOp::Isub,
                    args,
                } => {
                    let res = body.inst_results(site.inst)[0];
                    if body.value_type(res) != Type::Ptr {
                        return None;
                    }
                    let ok = if args[0] == sv {
                        iconst_of(body, args[1]).is_some()
                    } else if args[1] == sv && matches!(data, InstData::Binary { op: BinaryOp::Iadd, .. }) {
                        iconst_of(body, args[0]).is_some()
                    } else {
                        false
                    };
                    if !ok {
                        return None;
                    }
                    if !slot_vals[res.index()] {
                        slot_vals[res.index()] = true;
                        work.push_back(res);
                    }
                }
                InstData::Cast {
                    op: CastOp::Bitcast,
                    to: Type::Ptr,
                    arg,
                } if arg == sv => {
                    let res = body.inst_results(site.inst)[0];
                    if !slot_vals[res.index()] {
                        slot_vals[res.index()] = true;
                        work.push_back(res);
                    }
                }
                InstData::Load { ty, flags, offset, addr } if !flags.volatile && addr == sv => {
                    let (r, loff) = root_of(body, addr, i64::from(offset));
                    if r != Root::Slot(slot) {
                        return None;
                    }
                    let sz = u64::from(ty.bytes());
                    if ranges_overlap(loff, sz, byte_off, 8) {
                        if loff == byte_off && sz == 8 && matches!(ty, Type::Ptr | Type::I64) {
                            loads.push((site.block, site.pos, body.inst_results(site.inst)[0]));
                        } else {
                            return None;
                        }
                    }
                }
                InstData::Store { flags, offset, args } if !flags.volatile && args[1] == sv && args[0] != sv => {
                    let (r, soff) = root_of(body, args[1], i64::from(offset));
                    if r != Root::Slot(slot) {
                        return None;
                    }
                    let vty = body.value_type(args[0]);
                    let sz = u64::from(vty.bytes());
                    if ranges_overlap(soff, sz, byte_off, 8) {
                        if soff == byte_off && sz == 8 && matches!(vty, Type::Ptr | Type::I64) {
                            stores.push((site.block, site.pos, args[0]));
                        } else {
                            return None;
                        }
                    }
                }
                InstData::Memcpy { args } | InstData::Memmove { args } if args[2] != sv => {
                    let len = u64::try_from(iconst_of(body, args[2])?).ok()?;
                    if args[1] == sv {
                        let (r_src, src_off) = root_of(body, args[1], 0);
                        if r_src != Root::Slot(slot) {
                            return None;
                        }
                        if ranges_overlap(src_off, len, byte_off, 8) {
                            if !range_contains(src_off, len, byte_off, 8) {
                                return None;
                            }
                            let (r_dst, dst_off) = root_of(body, args[0], 0);
                            let Root::Slot(dst_slot) = r_dst else {
                                return None;
                            };
                            let new_off = dst_off.checked_add(byte_off.checked_sub(src_off)?)?;
                            copy_outs.push((dst_slot, new_off));
                        }
                    }
                    if args[0] == sv {
                        let (r_dst, dst_off) = root_of(body, args[0], 0);
                        if r_dst != Root::Slot(slot) {
                            return None;
                        }
                        if ranges_overlap(dst_off, len, byte_off, 8) {
                            if !range_contains(dst_off, len, byte_off, 8) {
                                return None;
                            }
                            let (r_src, src_off) = root_of(body, args[1], 0);
                            let Root::Slot(src_slot) = r_src else {
                                return None;
                            };
                            let new_off = src_off.checked_add(byte_off.checked_sub(dst_off)?)?;
                            copy_ins.push((src_slot, new_off));
                        }
                    }
                }
                InstData::Memset { args } if args[0] == sv && args[1] != sv && args[2] != sv => {
                    let len = u64::try_from(iconst_of(body, args[2])?).ok()?;
                    let (r, moff) = root_of(body, args[0], 0);
                    if r != Root::Slot(slot) {
                        return None;
                    }
                    if ranges_overlap(moff, len, byte_off, 8) {
                        if iconst_of(body, args[1]) == Some(0) && range_contains(moff, len, byte_off, 8) {
                            has_zero_memset = true;
                        } else {
                            return None;
                        }
                    }
                }
                InstData::Call {
                    callee: Callee::Direct(f),
                    args,
                }
                | InstData::Invoke {
                    callee: Callee::Direct(f),
                    args,
                    ..
                } => {
                    let call_args = body.list(args);
                    if !call_args.contains(&sv) {
                        continue;
                    }
                    module.func(f).body.as_ref()?;
                    let deep_mask = nocapture.deep_readonly.get(f.index()).copied().unwrap_or(0);
                    for (arg_idx, &arg) in call_args.iter().enumerate() {
                        if arg == sv && (arg_idx >= 64 || ((deep_mask >> arg_idx) & 1) == 0) {
                            return None;
                        }
                    }
                }
                _ => return None,
            }
        }
    }
    for &(_, _, sval) in &stores {
        if slot_vals[sval.index()] {
            return None;
        }
    }
    Some(TrackedSlot {
        kind: if has_zero_memset {
            DerivedKind::MaybeBasePtr
        } else {
            DerivedKind::BasePtr
        },
        has_zero_memset,
        stores,
        loads,
        copy_outs,
        copy_ins,
    })
}

fn slot_only_sentinels(module: &Module, body: &Body, graph: &UseGraph, nocapture: &EscapeNocapture, slot: u32, byte_off: i64) -> bool {
    let Some(info) = validate_tracked_slot(module, body, graph, nocapture, slot, byte_off) else {
        return false;
    };
    if !info.copy_ins.is_empty() {
        return false;
    }
    info.stores.iter().all(|&(_, _, sval)| is_const_sentinel(body, sval))
}

#[allow(clippy::too_many_arguments)]
fn analyze_alloc(
    module: &Module,
    body: &Body,
    cfg: &Cfg,
    graph: &UseGraph,
    nocapture: &EscapeNocapture,
    alloc_inst: Inst,
    alloc_block: Block,
    alloc_pos: u32,
    kind: AllocKind,
) -> Option<PromotionPlan> {
    let args = match body.insts[alloc_inst] {
        InstData::Call { args, .. } | InstData::Invoke { args, .. } => body.list(args),
        _ => return None,
    };
    let results = body.inst_results(alloc_inst);
    if results.len() != 1 || body.value_type(results[0]) != Type::Ptr {
        return None;
    }
    let ptr = results[0];
    let (size, align, zeroed) = extract_alloc_layout(body, kind, args)?;
    let in_cycle = block_in_cycle(body, alloc_block);

    let mut derived = vec![DerivedKind::None; body.values.len()];
    let mut work: VecDeque<Value> = VecDeque::new();
    let enqueue = |derived: &mut [DerivedKind], work: &mut VecDeque<Value>, v: Value, k: DerivedKind| {
        let next = derived[v.index()].join(k);
        if next != derived[v.index()] {
            derived[v.index()] = next;
            work.push_back(v);
        }
    };
    enqueue(&mut derived, &mut work, ptr, DerivedKind::BasePtr);

    let mut tracked_slots: BTreeMap<(u32, i64), TrackedSlot> = BTreeMap::new();
    let mut slot_work: VecDeque<(u32, i64, DerivedKind)> = VecDeque::new();
    let mut derived_params: BTreeSet<Value> = BTreeSet::new();
    let mut derived_selects: BTreeSet<Inst> = BTreeSet::new();
    let mut same_alloc_icmps: BTreeSet<Inst> = BTreeSet::new();
    let mut ptr_diffs: BTreeSet<Inst> = BTreeSet::new();
    let mut dealloc_insts: BTreeSet<Inst> = BTreeSet::new();
    let mut null_brifs: BTreeSet<Inst> = BTreeSet::new();
    let mut null_icmps: BTreeMap<Inst, (Value, bool)> = BTreeMap::new();
    let mut sentinel_icmps: BTreeSet<Inst> = BTreeSet::new();

    loop {
        while let Some((slot, byte_off, incoming_k)) = slot_work.pop_front() {
            let key = (slot, byte_off);
            let newly_inserted = !tracked_slots.contains_key(&key);
            let entry = match tracked_slots.entry(key) {
                std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
                std::collections::btree_map::Entry::Vacant(e) => {
                    let info = validate_tracked_slot(module, body, graph, nocapture, slot, byte_off)?;
                    e.insert(info)
                }
            };
            let prev_k = entry.kind;
            let next_k = prev_k.join(incoming_k.for_type(Type::Ptr));
            entry.kind = next_k;
            if newly_inserted || next_k != prev_k {
                for &(_, _, lv) in &entry.loads {
                    let lk = next_k.for_type(body.value_type(lv));
                    if lk == DerivedKind::None {
                        return None;
                    }
                    enqueue(&mut derived, &mut work, lv, lk);
                }
                for &(dst_slot, dst_off) in &entry.copy_outs {
                    slot_work.push_back((dst_slot, dst_off, next_k));
                }
            }
        }

        while let Some(v) = work.pop_front() {
            let k = derived[v.index()];
            for &site in graph.uses(v) {
                let data = body.insts[site.inst];
                if data.is_terminator() {
                    let mut edge_bad = false;
                    for_each_successor(body, site.inst, |call| {
                        let target = body.block_call(call).block;
                        let params = &body.blocks[target].params;
                        let cargs = body.block_call_args(call);
                        for (&arg, &param) in cargs.iter().zip(params.iter()) {
                            if arg == v {
                                if in_cycle && (target == alloc_block || !cfg.dominates(alloc_block, target)) {
                                    edge_bad = true;
                                    return;
                                }
                                let pk = k.for_type(body.value_type(param));
                                if pk == DerivedKind::None {
                                    edge_bad = true;
                                    return;
                                }
                                derived_params.insert(param);
                                enqueue(&mut derived, &mut work, param, pk);
                            }
                        }
                    });
                    if edge_bad {
                        return None;
                    }
                }
                match data {
                    InstData::Load { flags, addr, .. } => {
                        if flags.volatile || addr != v || !k.is_ptr() {
                            return None;
                        }
                    }
                    InstData::Store { flags, offset, args } => {
                        if flags.volatile {
                            return None;
                        }
                        if args[0] == v {
                            if args[1] == v {
                                return None;
                            }
                            let (r, byte_off) = root_of(body, args[1], i64::from(offset));
                            let Root::Slot(slot) = r else {
                                return None;
                            };
                            slot_work.push_back((slot, byte_off, k));
                        } else if args[1] == v {
                            if !k.is_ptr() {
                                return None;
                            }
                        } else {
                            return None;
                        }
                    }
                    InstData::Memcpy { args } | InstData::Memmove { args } => {
                        if args[2] == v || !k.is_ptr() {
                            return None;
                        }
                    }
                    InstData::Memset { args } => {
                        if args[0] != v || args[1] == v || args[2] == v || !k.is_ptr() {
                            return None;
                        }
                    }
                    InstData::Binary { op, args } => {
                        let res = body.inst_results(site.inst)[0];
                        let rty = body.value_type(res);
                        match op {
                            BinaryOp::Iadd if rty == Type::Ptr && k.is_ptr() => {
                                let other = if args[0] == v { args[1] } else { args[0] };
                                if args[0] == args[1] || derived[other.index()].is_some() {
                                    return None;
                                }
                                let rk = if is_zero_value(body, other) { k } else { DerivedKind::OffsetPtr };
                                enqueue(&mut derived, &mut work, res, rk);
                            }
                            BinaryOp::Isub if rty == Type::Ptr && k.is_ptr() => {
                                if args[1] == v {
                                    ptr_diffs.insert(site.inst);
                                } else if args[0] == v {
                                    if derived[args[1].index()].is_some() {
                                        ptr_diffs.insert(site.inst);
                                    } else {
                                        let rk = if is_zero_value(body, args[1]) { k } else { DerivedKind::OffsetPtr };
                                        enqueue(&mut derived, &mut work, res, rk);
                                    }
                                } else {
                                    return None;
                                }
                            }
                            BinaryOp::Isub if rty == Type::I64 && !k.is_ptr() => {
                                ptr_diffs.insert(site.inst);
                            }
                            _ => return None,
                        }
                    }
                    InstData::Cast {
                        op: CastOp::Bitcast,
                        to,
                        arg,
                    } if arg == v => {
                        let res = body.inst_results(site.inst)[0];
                        let rk = k.for_type(to);
                        if rk == DerivedKind::None {
                            return None;
                        }
                        enqueue(&mut derived, &mut work, res, rk);
                    }
                    InstData::Select { args } => {
                        if args[0] == v {
                            return None;
                        }
                        let res = body.inst_results(site.inst)[0];
                        let rk = k.for_type(body.value_type(res));
                        if rk == DerivedKind::None {
                            return None;
                        }
                        derived_selects.insert(site.inst);
                        enqueue(&mut derived, &mut work, res, rk);
                    }
                    InstData::Icmp { cond, args } => {
                        let other = if args[0] == v { args[1] } else { args[0] };
                        if matches!(cond, IntCC::Eq | IntCC::Ne) && args[0] != args[1] && is_zero_value(body, other) {
                            if !k.is_base_any() {
                                return None;
                            }
                            null_icmps.insert(site.inst, (v, cond == IntCC::Ne));
                        } else if matches!(cond, IntCC::Eq | IntCC::Ne) && args[0] != args[1] && is_const_sentinel(body, other) {
                            if !k.is_base_any() {
                                return None;
                            }
                            sentinel_icmps.insert(site.inst);
                        } else if matches!(cond, IntCC::Eq | IntCC::Ne | IntCC::Ult | IntCC::Ule | IntCC::Ugt | IntCC::Uge) {
                            same_alloc_icmps.insert(site.inst);
                        } else {
                            return None;
                        }
                    }
                    InstData::Brif { cond, .. } => {
                        if cond == v {
                            if !k.is_base_any() {
                                return None;
                            }
                            null_brifs.insert(site.inst);
                        }
                    }
                    InstData::Jump { .. } => {}
                    InstData::Switch { arg, .. } => {
                        if arg == v {
                            return None;
                        }
                    }
                    InstData::Call {
                        callee: Callee::Direct(f),
                        args,
                    }
                    | InstData::Invoke {
                        callee: Callee::Direct(f),
                        args,
                        ..
                    } => {
                        let call_args = body.list(args);
                        let used_as_call_arg = call_args.contains(&v);
                        if !used_as_call_arg {
                            continue;
                        }
                        if matches_dealloc(module, kind, f) {
                            if call_args[0] != v || call_args[1..].contains(&v) || !k.is_dealloc_base() {
                                return None;
                            }
                            dealloc_insts.insert(site.inst);
                        } else {
                            if is_dealloc_func(module, f) || is_realloc_func(module, f) {
                                return None;
                            }
                            let callee_fn = module.func(f);
                            let callee_safe = callee_fn.body.is_some() || is_safe_escape_nocapture_import(&callee_fn.name);
                            if !callee_safe || !k.is_ptr() {
                                return None;
                            }
                            let nc_mask = nocapture.shallow.get(f.index()).copied().unwrap_or(0);
                            for (arg_idx, &arg) in call_args.iter().enumerate() {
                                if arg == v && (arg_idx >= 64 || ((nc_mask >> arg_idx) & 1) == 0) {
                                    return None;
                                }
                            }
                        }
                    }
                    _ => return None,
                }
            }
        }

        if !slot_work.is_empty() {
            continue;
        }

        let mut degraded = false;
        for &param in &derived_params {
            let ValueDef::Param(block, p_idx) = body.values[param].def else {
                return None;
            };
            let pk = derived[param.index()];
            let mut need_k = pk;
            for &call in &graph.incoming[block.index()] {
                let cargs = body.block_call_args(call);
                let &arg = cargs.get(p_idx as usize)?;
                let ak = derived[arg.index()];
                if ak.is_some() {
                    if !ak.is_base_any() {
                        need_k = need_k.as_offset();
                    } else if !ak.is_exact_base() {
                        need_k = need_k.as_maybe_base();
                    }
                } else if is_const_sentinel(body, arg) {
                    need_k = need_k.as_maybe_base();
                } else {
                    return None;
                }
            }
            if need_k != pk {
                enqueue(&mut derived, &mut work, param, need_k);
                degraded = true;
            }
        }

        for &sel_inst in &derived_selects {
            let InstData::Select { args } = body.insts[sel_inst] else {
                return None;
            };
            let res = body.inst_results(sel_inst)[0];
            let rk = derived[res.index()];
            let mut need_k = rk;
            for &arm in &[args[1], args[2]] {
                let ak = derived[arm.index()];
                if ak.is_some() {
                    if !ak.is_base_any() {
                        need_k = need_k.as_offset();
                    } else if !ak.is_exact_base() {
                        need_k = need_k.as_maybe_base();
                    }
                } else if is_const_sentinel(body, arm) {
                    need_k = need_k.as_maybe_base();
                } else {
                    return None;
                }
            }
            if need_k != rk {
                enqueue(&mut derived, &mut work, res, need_k);
                degraded = true;
            }
        }

        let keys: Vec<(u32, i64)> = tracked_slots.keys().copied().collect();
        for key in keys {
            let prev_k = tracked_slots[&key].kind;
            let mut need_k = prev_k;
            if tracked_slots[&key].has_zero_memset {
                need_k = need_k.as_maybe_base();
            }
            let stores = tracked_slots[&key].stores.clone();
            for (_, _, sval) in stores {
                let sk = derived[sval.index()];
                if sk.is_some() {
                    if !sk.is_base_any() {
                        need_k = need_k.as_offset();
                    } else if !sk.is_exact_base() {
                        need_k = need_k.as_maybe_base();
                    }
                } else if is_const_sentinel(body, sval) {
                    need_k = need_k.as_maybe_base();
                } else {
                    return None;
                }
            }
            let copy_ins = tracked_slots[&key].copy_ins.clone();
            for (src_slot, src_off) in copy_ins {
                if let Some(src_entry) = tracked_slots.get(&(src_slot, src_off)) {
                    need_k = need_k.join(src_entry.kind);
                } else if slot_only_sentinels(module, body, graph, nocapture, src_slot, src_off) {
                    need_k = need_k.as_maybe_base();
                } else {
                    return None;
                }
            }
            if need_k != prev_k {
                slot_work.push_back((key.0, key.1, need_k));
                degraded = true;
            }
        }

        if !degraded && work.is_empty() && slot_work.is_empty() {
            break;
        }
    }

    for &icmp_inst in &same_alloc_icmps {
        let InstData::Icmp { args, .. } = body.insts[icmp_inst] else {
            return None;
        };
        if !derived[args[0].index()].is_some() || !derived[args[1].index()].is_some() {
            return None;
        }
    }

    for &icmp_inst in &sentinel_icmps {
        let InstData::Icmp { args, .. } = body.insts[icmp_inst] else {
            return None;
        };
        let d0 = derived[args[0].index()];
        let d1 = derived[args[1].index()];
        let ok = (d0.is_base_any() && is_const_sentinel(body, args[1])) || (d1.is_base_any() && is_const_sentinel(body, args[0]));
        if !ok {
            return None;
        }
    }

    for &sub_inst in &ptr_diffs {
        let InstData::Binary { args, .. } = body.insts[sub_inst] else {
            return None;
        };
        let res = body.inst_results(sub_inst)[0];
        if !derived[args[0].index()].is_some() || !derived[args[1].index()].is_some() || derived[res.index()].is_some() {
            return None;
        }
    }

    for &dealloc_inst in &dealloc_insts {
        let args = match body.insts[dealloc_inst] {
            InstData::Call { args, .. } | InstData::Invoke { args, .. } => body.list(args),
            _ => return None,
        };
        if !derived[args[0].index()].is_dealloc_base() {
            return None;
        }
    }

    let mut folded_icmps = BTreeMap::new();
    for (inst, (v, is_ne)) in null_icmps {
        if !derived[v.index()].is_base_any() {
            return None;
        }
        if derived[v.index()].is_exact_base() {
            folded_icmps.insert(inst, is_ne);
        }
    }

    let mut folded_brifs = BTreeSet::new();
    for br_inst in null_brifs {
        let InstData::Brif { cond, .. } = body.insts[br_inst] else {
            return None;
        };
        if !derived[cond.index()].is_base_any() {
            return None;
        }
        if derived[cond.index()].is_exact_base() {
            folded_brifs.insert(br_inst);
        }
    }

    if in_cycle {
        for (vi, &k) in derived.iter().enumerate() {
            if !k.is_some() || Value::new(vi) == ptr {
                continue;
            }
            match body.values[Value::new(vi)].def {
                ValueDef::Param(b, _) => {
                    if b == alloc_block || !cfg.dominates(alloc_block, b) {
                        return None;
                    }
                }
                ValueDef::Result(inst, _) => {
                    let (ib, ip) = graph.inst_loc[inst.index()];
                    if ib.0 == u32::MAX || !strictly_precedes(cfg, alloc_block, alloc_pos, ib, ip) {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        for entry in tracked_slots.values() {
            if entry.loads.is_empty() {
                continue;
            }
            if !entry.copy_ins.is_empty() || entry.has_zero_memset {
                return None;
            }
            let has_dom_store = entry.stores.iter().any(|&(sb, sp, _)| {
                strictly_precedes(cfg, alloc_block, alloc_pos, sb, sp)
                    && entry.loads.iter().all(|&(lb, lp, _)| strictly_precedes(cfg, sb, sp, lb, lp))
            });
            if !has_dom_store {
                return None;
            }
        }
    }

    Some(PromotionPlan {
        alloc_inst,
        alloc_block,
        size,
        align,
        zeroed,
        dealloc_insts,
        null_brifs: folded_brifs,
        null_icmps: folded_icmps,
    })
}

fn strip_alloc_shim_markers(module: &Module, body: &mut Body) -> bool {
    let mut changed = false;
    let mut removed_any = false;
    for b_idx in 0..body.layout.len() {
        let block = body.layout[b_idx];
        let insts = &mut body.blocks[block].insts;
        let mut w = 0usize;
        for r in 0..insts.len() {
            let inst = insts[r];
            match body.insts[inst] {
                InstData::Call {
                    callee: Callee::Direct(f), ..
                } if module.func(f).sig.returns.is_empty() && is_alloc_shim_marker(&module.func(f).name) => {
                    changed = true;
                    continue;
                }
                InstData::Invoke {
                    callee: Callee::Direct(f),
                    normal,
                    ..
                } if module.func(f).sig.returns.is_empty() && is_alloc_shim_marker(&module.func(f).name) => {
                    body.insts[inst] = InstData::Jump { dest: normal };
                    changed = true;
                    removed_any = true;
                }
                _ => {}
            }
            insts[w] = inst;
            w += 1;
        }
        insts.truncate(w);
    }
    if removed_any {
        remove_unreachable(body);
    }
    changed
}

fn apply_plan(body: &mut Body, plan: &PromotionPlan) {
    let slot = body.make_slot(plan.size, plan.align);
    let ptr = body.inst_results(plan.alloc_inst)[0];
    let invoke_normal = match body.insts[plan.alloc_inst] {
        InstData::Invoke { normal, .. } => Some(normal),
        _ => None,
    };
    body.insts[plan.alloc_inst] = InstData::StackAddr { slot, offset: 0 };

    let mut extra_insts: Vec<Inst> = Vec::new();
    if plan.zeroed {
        let z_inst = body.make_inst(InstData::Iconst { ty: Type::I8, imm: 0 }, &[Type::I8]);
        let z_val = body.inst_results(z_inst)[0];
        let len_inst = body.make_inst(
            InstData::Iconst {
                ty: Type::Ptr,
                imm: u128::from(plan.size),
            },
            &[Type::Ptr],
        );
        let len_val = body.inst_results(len_inst)[0];
        let ms_inst = body.make_inst(
            InstData::Memset {
                args: [ptr, z_val, len_val],
            },
            &[],
        );
        extra_insts.push(z_inst);
        extra_insts.push(len_inst);
        extra_insts.push(ms_inst);
    }
    if let Some(normal) = invoke_normal {
        let jmp_inst = body.make_inst(InstData::Jump { dest: normal }, &[]);
        extra_insts.push(jmp_inst);
    }
    if !extra_insts.is_empty() {
        let block_insts = &mut body.blocks[plan.alloc_block].insts;
        if let Some(pos) = block_insts.iter().position(|&i| i == plan.alloc_inst) {
            block_insts.splice(pos + 1..pos + 1, extra_insts);
        }
    }

    for (&inst, &is_ne) in &plan.null_icmps {
        body.insts[inst] = InstData::Iconst {
            ty: Type::I8,
            imm: u128::from(is_ne),
        };
    }

    for &inst in &plan.null_brifs {
        if let InstData::Brif { then_dest, .. } = body.insts[inst] {
            body.insts[inst] = InstData::Jump { dest: then_dest };
        }
    }

    let mut remove_calls: BTreeSet<Inst> = BTreeSet::new();
    for &inst in &plan.dealloc_insts {
        match body.insts[inst] {
            InstData::Invoke { normal, .. } => {
                body.insts[inst] = InstData::Jump { dest: normal };
            }
            InstData::Call { .. } => {
                remove_calls.insert(inst);
            }
            _ => {}
        }
    }
    if !remove_calls.is_empty() {
        for &block in &body.layout {
            body.blocks[block].insts.retain(|i| !remove_calls.contains(i));
        }
    }
}

pub(crate) fn has_alloc_call(module: &Module, body: &Body) -> bool {
    for &block in &body.layout {
        for &inst in &body.blocks[block].insts {
            let callee = match body.insts[inst] {
                InstData::Call {
                    callee: Callee::Direct(f), ..
                }
                | InstData::Invoke {
                    callee: Callee::Direct(f), ..
                } => f,
                _ => continue,
            };
            if alloc_kind(module, callee).is_some() {
                return true;
            }
        }
    }
    false
}

pub fn run(module: &Module, body: &mut Body, nocapture: &[u64]) -> bool {
    let facts = EscapeNocapture::from_shallow(nocapture);
    run_with_facts(module, body, &facts)
}

pub fn run_with_facts(module: &Module, body: &mut Body, nocapture: &EscapeNocapture) -> bool {
    let fast_valid = nocapture.func_flags.len() == module.funcs.len();
    if fast_valid && !nocapture.has_any_alloc && !nocapture.has_any_shim {
        return false;
    }
    let mut changed = if !fast_valid || nocapture.has_any_shim {
        strip_alloc_shim_markers(module, body)
    } else {
        false
    };
    if !nocapture.has_alloc_call_fast(module, body) {
        return changed;
    }

    let mut total_promoted_bytes: u32 = 0;
    type EscapeBuf = (UseGraph, Vec<(Inst, Block, u32, AllocKind)>);
    thread_local! {
        static ESCAPE_GRAPH: std::cell::RefCell<EscapeBuf> = const {
            std::cell::RefCell::new((UseGraph::empty(), Vec::new()))
        };
    }
    for _ in 0..ESCAPE_ROUNDS_MAX {
        remove_unreachable(body);
        let cfg = borrow_cfg(body);
        let plans = ESCAPE_GRAPH.with(|cell| {
            let mut guard = cell.borrow_mut();
            let (graph, candidates) = &mut *guard;
            candidates.clear();
            for &block in &cfg.rpo {
                for (pos, &inst) in body.blocks[block].insts.iter().enumerate() {
                    let callee = match body.insts[inst] {
                        InstData::Call {
                            callee: Callee::Direct(f), ..
                        }
                        | InstData::Invoke {
                            callee: Callee::Direct(f), ..
                        } => f,
                        _ => continue,
                    };
                    if let Some(kind) = alloc_kind(module, callee) {
                        candidates.push((inst, block, pos as u32, kind));
                    }
                }
            }
            if candidates.is_empty() {
                return Vec::new();
            }
            graph.rebuild(body, &cfg);
            let mut plans: Vec<PromotionPlan> = Vec::new();
            let mut used_deallocs: BTreeSet<Inst> = BTreeSet::new();
            for &(inst, block, pos, kind) in candidates.iter() {
                if let Some(plan) = analyze_alloc(module, body, &cfg, graph, nocapture, inst, block, pos, kind) {
                    if total_promoted_bytes.saturating_add(plan.size) > FUNC_PROMOTED_BYTES_MAX {
                        continue;
                    }
                    if plan.dealloc_insts.iter().any(|d| used_deallocs.contains(d)) {
                        continue;
                    }
                    for &d in &plan.dealloc_insts {
                        used_deallocs.insert(d);
                    }
                    total_promoted_bytes += plan.size;
                    plans.push(plan);
                }
            }
            plans
        });
        drop(cfg);
        if plans.is_empty() {
            break;
        }
        for plan in &plans {
            apply_plan(body, plan);
        }
        remove_unreachable(body);
        changed = true;
    }
    changed
}
