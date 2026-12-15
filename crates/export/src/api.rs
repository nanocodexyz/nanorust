use crate::mir::{Body, Op, Operand, Place, Proj, Rvalue, Statement, Terminator};
use crate::read::Record;
use crate::schema::{
    self, CHILD_PUBLIC, CHILD_REEXPORT, Const, DEF_CONST_FN, DEF_FOREIGN, DEF_INLINE, DEF_PUBLIC, DefKind, GA_FUNCTION, GA_MEMORY,
    GA_STATIC, GA_TYPE_ID, GA_VTABLE, MC_INDIRECT, MC_PTR, MC_SLICE, MC_TY, MC_UNEVALUATED, NONE, Pred, TAG_CONST, TAG_PRED, TAG_REGION,
    TAG_TY, Ty,
};
use crate::section::S;
use crate::text::Text;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write;

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be,
    0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa,
    0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85,
    0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
    0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f,
    0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

struct Sha256 {
    state: [u32; 8],
    buffer: [u8; 64],
    len: usize,
    total: u64,
}

impl Sha256 {
    fn new() -> Self {
        Self {
            state: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
            ],
            buffer: [0; 64],
            len: 0,
            total: 0,
        }
    }

    fn update(&mut self, mut data: &[u8]) {
        self.total = self.total.wrapping_add(data.len() as u64);
        if self.len > 0 {
            let take = (64 - self.len).min(data.len());
            self.buffer[self.len..self.len + take].copy_from_slice(&data[..take]);
            self.len += take;
            data = &data[take..];
            if self.len == 64 {
                let block = self.buffer;
                self.compress(&block);
                self.len = 0;
            }
        }
        while data.len() >= 64 {
            let mut block = [0u8; 64];
            block.copy_from_slice(&data[..64]);
            self.compress(&block);
            data = &data[64..];
        }
        if !data.is_empty() {
            self.buffer[..data.len()].copy_from_slice(data);
            self.len = data.len();
        }
    }

    fn field(&mut self, tag: &str, value: &[u8]) {
        self.update(&(tag.len() as u32).to_le_bytes());
        self.update(tag.as_bytes());
        self.update(&(value.len() as u64).to_le_bytes());
        self.update(value);
    }

    fn compress(&mut self, block: &[u8; 64]) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([block[i * 4], block[i * 4 + 1], block[i * 4 + 2], block[i * 4 + 3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = self.state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);
            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        self.state[0] = self.state[0].wrapping_add(a);
        self.state[1] = self.state[1].wrapping_add(b);
        self.state[2] = self.state[2].wrapping_add(c);
        self.state[3] = self.state[3].wrapping_add(d);
        self.state[4] = self.state[4].wrapping_add(e);
        self.state[5] = self.state[5].wrapping_add(f);
        self.state[6] = self.state[6].wrapping_add(g);
        self.state[7] = self.state[7].wrapping_add(h);
    }

    fn finish(mut self) -> [u8; 32] {
        let bits = self.total.wrapping_mul(8);
        self.update(&[0x80]);
        let zeros = [0u8; 64];
        if self.len > 56 {
            self.update(&zeros[..64 - self.len]);
        }
        self.update(&zeros[..56 - self.len]);
        self.update(&bits.to_be_bytes());
        let mut out = [0u8; 32];
        for (i, word) in self.state.iter().enumerate() {
            out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
        }
        out
    }
}

struct Walker<'r, 'a> {
    record: &'r Record<'a>,
    reachable: Vec<bool>,
    mir_needed: Vec<bool>,
    visited_ty: Vec<bool>,
    visited_const: Vec<bool>,
    visited_pred: Vec<bool>,
    visited_mc: Vec<bool>,
    visited_ga: Vec<bool>,
    visited_gen: Vec<bool>,
    mir_by_def: BTreeMap<u32, Vec<usize>>,
    queue: VecDeque<u32>,
}

impl<'r, 'a> Walker<'r, 'a> {
    fn new(record: &'r Record<'a>) -> Self {
        let mut mir_by_def: BTreeMap<u32, Vec<usize>> = BTreeMap::new();
        for row in 0..record.rows(S::MirDef) {
            let def = record.u32(S::MirDef, row);
            mir_by_def.entry(def).or_default().push(row);
        }
        Self {
            record,
            reachable: vec![false; record.defs()],
            mir_needed: vec![false; record.defs()],
            visited_ty: vec![false; record.rows(S::TyKind)],
            visited_const: vec![false; record.rows(S::ConstKind)],
            visited_pred: vec![false; record.rows(S::PredKind)],
            visited_mc: vec![false; record.rows(S::McKind)],
            visited_ga: vec![false; record.rows(S::GaKind)],
            visited_gen: vec![false; record.rows(S::GenParent)],
            mir_by_def,
            queue: VecDeque::new(),
        }
    }

    fn is_local(&self, def: u32) -> bool {
        (def as usize) < self.reachable.len() && self.record.def_flags(def) & DEF_FOREIGN == 0
    }

    fn mark_def(&mut self, def: u32) {
        if def == NONE {
            return;
        }
        let idx = def as usize;
        if idx < self.reachable.len() && !self.reachable[idx] {
            self.reachable[idx] = true;
            self.queue.push_back(def);
        }
    }

    fn visit_arg(&mut self, arg: u32) {
        let (tag, id) = schema::untag(arg);
        match tag {
            TAG_TY => self.visit_ty(id),
            TAG_REGION => {}
            TAG_CONST => self.visit_const(id),
            TAG_PRED => self.visit_pred(id),
            _ => {}
        }
    }

    fn visit_list(&mut self, list: u32) {
        if list == NONE {
            return;
        }
        for arg in self.record.list(list) {
            self.visit_arg(arg);
        }
    }

    fn visit_ty(&mut self, ty: u32) {
        if ty == NONE {
            return;
        }
        let row = ty as usize;
        if row >= self.visited_ty.len() || self.visited_ty[row] {
            return;
        }
        self.visited_ty[row] = true;
        let kind = self.record.ty_kind(ty);
        let ops = self.record.ty_ops(ty);
        match kind {
            Ty::Adt | Ty::Foreign | Ty::FnDef | Ty::Closure | Ty::CoroutineClosure | Ty::Coroutine | Ty::CoroutineWitness => {
                self.mark_def(ops[0]);
            }
            Ty::Array => {
                self.visit_ty(ops[0]);
                self.visit_const(ops[1]);
            }
            Ty::Slice | Ty::RawPtr | Ty::Pat | Ty::Ref => {
                self.visit_ty(ops[0]);
            }
            Ty::Alias => {
                self.mark_def(ops[1]);
            }
            _ => {}
        }
        let list = self.record.ty_list(ty);
        self.visit_list(list);
    }

    fn visit_const(&mut self, konst: u32) {
        if konst == NONE {
            return;
        }
        let row = konst as usize;
        if row >= self.visited_const.len() || self.visited_const[row] {
            return;
        }
        self.visited_const[row] = true;
        let a = self.record.u32(S::ConstA, row);
        match Const::from_u8(self.record.u8(S::ConstKind, row)) {
            Some(Const::Leaf | Const::Branch) => self.visit_ty(a),
            Some(Const::Unevaluated) => self.mark_def(a),
            _ => {}
        }
        let list = self.record.u32(S::ConstList, row);
        self.visit_list(list);
    }

    fn visit_pred(&mut self, pred: u32) {
        if pred == NONE {
            return;
        }
        let row = pred as usize;
        if row >= self.visited_pred.len() || self.visited_pred[row] {
            return;
        }
        self.visited_pred[row] = true;
        let def = self.record.u32(S::PredDef, row);
        self.mark_def(def);
        let list = self.record.u32(S::PredList, row);
        self.visit_list(list);
        let term = self.record.u32(S::PredTerm, row);
        if matches!(
            Pred::from_u8(self.record.u8(S::PredKind, row)),
            Some(Pred::Projection | Pred::ExProjection)
        ) {
            self.visit_arg(term);
        }
    }

    fn visit_generics(&mut self, generics: u32) {
        if generics == NONE {
            return;
        }
        let row = generics as usize;
        if row >= self.visited_gen.len() || self.visited_gen[row] {
            return;
        }
        self.visited_gen[row] = true;
        let parent = self.record.u32(S::GenParent, row);
        self.mark_def(parent);
        for param in self.record.csr(S::GenParamStart, row) {
            let pdef = self.record.u32(S::ParamDef, param);
            self.mark_def(pdef);
            let default = self.record.u32(S::ParamDefault, param);
            if default != NONE {
                self.visit_arg(default);
            }
        }
        let preds = self.record.u32(S::GenPreds, row);
        self.visit_list(preds);
    }

    fn visit_mir_const(&mut self, mc: u32) {
        if mc == NONE {
            return;
        }
        let row = mc as usize;
        if row >= self.visited_mc.len() || self.visited_mc[row] {
            return;
        }
        self.visited_mc[row] = true;
        let ty = self.record.u32(S::McTy, row);
        self.visit_ty(ty);
        let a = self.record.u32(S::McA, row);
        let b = self.record.u32(S::McB, row);
        match self.record.u8(S::McKind, row) {
            MC_TY => self.visit_const(a),
            MC_UNEVALUATED => {
                self.mark_def(a);
                self.visit_list(b);
            }
            MC_PTR | MC_SLICE | MC_INDIRECT => self.visit_global_alloc(a),
            _ => {}
        }
    }

    fn visit_global_alloc(&mut self, ga: u32) {
        if ga == NONE {
            return;
        }
        let row = ga as usize;
        if row >= self.visited_ga.len() || self.visited_ga[row] {
            return;
        }
        self.visited_ga[row] = true;
        let a = self.record.u32(S::GaA, row);
        let b = self.record.u32(S::GaB, row);
        let c = self.record.u32(S::GaC, row);
        match self.record.u8(S::GaKind, row) {
            GA_FUNCTION => {
                self.mark_def(a);
                self.visit_list(b);
            }
            GA_VTABLE => {
                self.visit_ty(a);
                self.visit_pred(b);
            }
            GA_STATIC => {
                self.mark_def(a);
            }
            GA_MEMORY => {
                let alloc = a as usize;
                if alloc + 1 < self.record.rows(S::AllocProvStart) {
                    for prov in self.record.csr(S::AllocProvStart, alloc) {
                        let target = self.record.u32(S::ProvRef, prov);
                        self.visit_global_alloc(target);
                    }
                }
            }
            GA_TYPE_ID => {
                self.visit_ty(a);
                let _ = (b, c);
            }
            _ => {}
        }
    }

    fn visit_place(&mut self, place: Place<'r, 'a>) {
        for proj in place.projections() {
            match proj {
                Proj::Field { ty, .. } | Proj::OpaqueCast { ty } | Proj::UnwrapUnsafeBinder { ty } => self.visit_ty(ty),
                _ => {}
            }
        }
    }

    fn visit_operand(&mut self, operand: Operand<'r, 'a>) {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => self.visit_place(place),
            Operand::Const(mc) => self.visit_mir_const(mc),
            Operand::RuntimeChecks(_) => {}
        }
    }

    fn visit_mir_body(&mut self, row: usize) {
        let body = Body::new(self.record, row);
        for (ty, _) in body.locals() {
            self.visit_ty(ty);
        }
        for blk in 0..body.block_count() {
            let data = body.block(blk as u32);
            for op in data.ops() {
                match op {
                    Op::Statement(stmt) => match stmt {
                        Statement::Assign { place, rvalue } => {
                            self.visit_place(place);
                            match rvalue {
                                Rvalue::Use { operand, .. } => self.visit_operand(operand),
                                Rvalue::Repeat { operand, count } => {
                                    self.visit_operand(operand);
                                    self.visit_const(count);
                                }
                                Rvalue::Ref { place, .. }
                                | Rvalue::RawPtr { place, .. }
                                | Rvalue::Discriminant { place }
                                | Rvalue::CopyForDeref { place } => self.visit_place(place),
                                Rvalue::Reborrow { ty, place, .. } => {
                                    self.visit_ty(ty);
                                    self.visit_place(place);
                                }
                                Rvalue::ThreadLocalRef { def } => self.mark_def(def),
                                Rvalue::Cast { operand, ty, .. } | Rvalue::WrapUnsafeBinder { operand, ty } => {
                                    self.visit_operand(operand);
                                    self.visit_ty(ty);
                                }
                                Rvalue::Binary { left, right, .. } => {
                                    self.visit_operand(left);
                                    self.visit_operand(right);
                                }
                                Rvalue::Unary { operand, .. } => self.visit_operand(operand),
                                Rvalue::Aggregate {
                                    kind, a, list, operands, ..
                                } => {
                                    match kind {
                                        schema::AGG_ARRAY | schema::AGG_RAW_PTR => self.visit_ty(a),
                                        schema::AGG_TUPLE => {}
                                        _ => {
                                            self.mark_def(a);
                                            self.visit_list(list);
                                        }
                                    }
                                    for op in operands.iter() {
                                        self.visit_operand(op);
                                    }
                                }
                            }
                        }
                        Statement::SetDiscriminant { place, .. } => self.visit_place(place),
                        Statement::Assume { operand } => self.visit_operand(operand),
                        Statement::CopyNonOverlapping { src, dst, count } => {
                            self.visit_operand(src);
                            self.visit_operand(dst);
                            self.visit_operand(count);
                        }
                        Statement::StorageLive { .. } | Statement::StorageDead { .. } => {}
                    },
                    Op::Terminator(term) => match term {
                        Terminator::Switch { discr, .. } => self.visit_operand(discr),
                        Terminator::Drop { place, drop, .. } => {
                            self.visit_place(place);
                            self.mark_def(drop);
                        }
                        Terminator::Call {
                            func, args, destination, ..
                        } => {
                            self.visit_operand(func);
                            for op in args.iter() {
                                self.visit_operand(op);
                            }
                            self.visit_place(destination);
                        }
                        Terminator::TailCall { func, args, .. } => {
                            self.visit_operand(func);
                            for op in args.iter() {
                                self.visit_operand(op);
                            }
                        }
                        Terminator::Assert { cond, message, .. } => {
                            self.visit_operand(cond);
                            match message {
                                crate::mir::AssertMessage::BoundsCheck { len, index } => {
                                    self.visit_operand(len);
                                    self.visit_operand(index);
                                }
                                crate::mir::AssertMessage::Overflow { left, right, .. } => {
                                    self.visit_operand(left);
                                    self.visit_operand(right);
                                }
                                crate::mir::AssertMessage::OverflowNeg { operand }
                                | crate::mir::AssertMessage::DivisionByZero { operand }
                                | crate::mir::AssertMessage::RemainderByZero { operand }
                                | crate::mir::AssertMessage::InvalidEnum { operand } => {
                                    self.visit_operand(operand);
                                }
                                crate::mir::AssertMessage::Misaligned { required, found } => {
                                    self.visit_operand(required);
                                    self.visit_operand(found);
                                }
                                crate::mir::AssertMessage::Other { .. } => {}
                            }
                        }
                        Terminator::Goto { .. }
                        | Terminator::Resume
                        | Terminator::Terminate { .. }
                        | Terminator::Return
                        | Terminator::Unreachable
                        | Terminator::Unsupported => {}
                    },
                }
            }
        }
    }

    fn has_generic_params(&self, mut def: u32) -> bool {
        let mut depth = 0usize;
        while def != NONE && depth < 16 {
            depth += 1;
            let gen_id = self.record.def_generics(def);
            if gen_id == NONE {
                break;
            }
            let row = gen_id as usize;
            if row + 1 < self.record.rows(S::GenParamStart) && !self.record.csr(S::GenParamStart, row).is_empty() {
                return true;
            }
            def = self.record.u32(S::GenParent, row);
        }
        false
    }

    fn needs_cross_crate_mir(&self, def: u32) -> bool {
        if !self.is_local(def) || !self.mir_by_def.contains_key(&def) {
            return false;
        }
        let flags = self.record.def_flags(def);
        if flags & (DEF_INLINE | DEF_CONST_FN) != 0 {
            return true;
        }
        if self.has_generic_params(def) {
            return true;
        }
        match DefKind::from_u8(self.record.def_kind(def)) {
            Some(
                DefKind::Const
                | DefKind::AssocConst
                | DefKind::AnonConst
                | DefKind::InlineConst
                | DefKind::Closure
                | DefKind::SyntheticCoroutineBody
                | DefKind::OpaqueTy,
            ) => true,
            Some(DefKind::AssocFn) => {
                let parent = self.record.def_parent(def);
                parent != NONE && DefKind::from_u8(self.record.def_kind(parent)) == Some(DefKind::Trait)
            }
            _ => false,
        }
    }

    fn ty_mentions_external_or_reachable(&self, ty: u32, seen: &mut BTreeSet<u32>) -> bool {
        if ty == NONE || !seen.insert(ty) {
            return false;
        }
        let kind = self.record.ty_kind(ty);
        let ops = self.record.ty_ops(ty);
        let check_def = |d: u32| -> bool {
            if d == NONE {
                return false;
            }
            let idx = d as usize;
            idx < self.reachable.len() && (self.record.def_flags(d) & DEF_FOREIGN != 0 || self.reachable[idx])
        };
        match kind {
            Ty::Adt | Ty::Foreign | Ty::FnDef | Ty::Closure | Ty::CoroutineClosure | Ty::Coroutine | Ty::CoroutineWitness => {
                if check_def(ops[0]) {
                    return true;
                }
            }
            Ty::Array => {
                if self.ty_mentions_external_or_reachable(ops[0], seen) {
                    return true;
                }
            }
            Ty::Slice | Ty::RawPtr | Ty::Pat | Ty::Ref => {
                if self.ty_mentions_external_or_reachable(ops[0], seen) {
                    return true;
                }
            }
            Ty::Alias => {
                if check_def(ops[1]) {
                    return true;
                }
            }
            Ty::Bool | Ty::Char | Ty::Int | Ty::Uint | Ty::Float | Ty::Str | Ty::Never | Ty::FnPtr | Ty::Tuple | Ty::Dynamic => {
                return true;
            }
            _ => {}
        }
        let list = self.record.ty_list(ty);
        if list != NONE {
            for arg in self.record.list(list) {
                let (tag, id) = schema::untag(arg);
                if tag == TAG_TY && self.ty_mentions_external_or_reachable(id, seen) {
                    return true;
                }
            }
        }
        false
    }

    fn drain(&mut self) {
        while let Some(def) = self.queue.pop_front() {
            if !self.is_local(def) {
                continue;
            }
            let kind = DefKind::from_u8(self.record.def_kind(def));
            self.visit_generics(self.record.def_generics(def));
            self.visit_ty(self.record.def_type(def));
            let extra = self.record.def_extra(def);
            match kind {
                Some(DefKind::Struct | DefKind::Enum | DefKind::Union) if extra != NONE => {
                    let adt = extra as usize;
                    if adt < self.record.rows(S::AdtDef) {
                        for var in self.record.csr(S::AdtVariantStart, adt) {
                            self.mark_def(self.record.u32(S::VarDef, var));
                            for field in self.record.csr(S::VarFieldStart, var) {
                                self.mark_def(self.record.u32(S::FieldDef, field));
                                self.visit_ty(self.record.u32(S::FieldTy, field));
                            }
                        }
                    }
                }
                Some(DefKind::Trait) if extra != NONE => {
                    let tr = extra as usize;
                    if tr < self.record.rows(S::TraitDef) {
                        let assoc_list = self.record.u32(S::TraitAssoc, tr);
                        if assoc_list != NONE {
                            for assoc_row in self.record.list(assoc_list) {
                                self.mark_def(self.record.u32(S::AssocDef, assoc_row as usize));
                            }
                        }
                        let vtable = self.record.u32(S::TraitVtable, tr);
                        self.visit_list(vtable);
                    }
                }
                Some(DefKind::Impl) if extra != NONE => {
                    let imp = extra as usize;
                    if imp < self.record.rows(S::ImplDef) {
                        let tr_def = self.record.u32(S::ImplTrait, imp);
                        self.mark_def(tr_def);
                        self.visit_list(self.record.u32(S::ImplList, imp));
                        self.visit_ty(self.record.u32(S::ImplSelf, imp));
                        let assoc_list = self.record.u32(S::ImplAssoc, imp);
                        if assoc_list != NONE {
                            for assoc_row in self.record.list(assoc_list) {
                                let assoc_def = self.record.u32(S::AssocDef, assoc_row as usize);
                                if tr_def != NONE || (self.record.def_flags(assoc_def) & DEF_PUBLIC != 0) {
                                    self.mark_def(assoc_def);
                                }
                            }
                        }
                    }
                }
                Some(DefKind::Const | DefKind::AssocConst) if extra != NONE => {
                    self.visit_mir_const(extra);
                }
                Some(DefKind::Mod) => {
                    for row in self.record.children(def) {
                        if self.record.u8(S::ChildFlags, row) & (CHILD_PUBLIC | CHILD_REEXPORT) != 0 {
                            self.mark_def(self.record.u32(S::ChildRes, row));
                        }
                    }
                }
                _ => {}
            }
            if self.needs_cross_crate_mir(def) && !self.mir_needed[def as usize] {
                self.mir_needed[def as usize] = true;
                if let Some(rows) = self.mir_by_def.get(&def).cloned() {
                    for row in rows {
                        self.visit_mir_body(row);
                    }
                }
            }
        }
    }

    fn run(&mut self) {
        let defs = self.record.defs();
        for def in 0..defs {
            let def_u32 = def as u32;
            if !self.is_local(def_u32) {
                continue;
            }
            let flags = self.record.def_flags(def_u32);
            let kind = DefKind::from_u8(self.record.def_kind(def_u32));
            let is_root = self.record.def_parent(def_u32) == NONE && kind == Some(DefKind::Mod);
            if is_root || flags & DEF_PUBLIC != 0 || kind == Some(DefKind::GlobalAsm) {
                self.mark_def(def_u32);
            }
        }
        for row in 0..self.record.rows(S::LangDef) {
            self.mark_def(self.record.u32(S::LangDef, row));
        }
        for row in 0..self.record.rows(S::ChildFlags) {
            if self.record.u8(S::ChildFlags, row) & (CHILD_PUBLIC | CHILD_REEXPORT) != 0 {
                self.mark_def(self.record.u32(S::ChildRes, row));
            }
        }
        for row in 0..self.record.rows(S::MonoDef) {
            let sym = self.record.str(self.record.u32(S::MonoSymbol, row));
            if !sym.is_empty() && !sym.starts_with("_RN") && !sym.starts_with("_ZN") {
                self.mark_def(self.record.u32(S::MonoDef, row));
            }
        }
        loop {
            self.drain();
            let mut added = false;
            let mut seen = BTreeSet::new();
            for imp in 0..self.record.rows(S::ImplDef) {
                let imp_def = self.record.u32(S::ImplDef, imp);
                if (imp_def as usize) >= self.reachable.len() || self.reachable[imp_def as usize] {
                    continue;
                }
                let tr_def = self.record.u32(S::ImplTrait, imp);
                let self_ty = self.record.u32(S::ImplSelf, imp);
                let tr_exposed = tr_def != NONE && (self.record.def_flags(tr_def) & DEF_FOREIGN != 0 || self.reachable[tr_def as usize]);
                seen.clear();
                let self_exposed = self.ty_mentions_external_or_reachable(self_ty, &mut seen);
                if tr_exposed || self_exposed {
                    self.mark_def(imp_def);
                    added = true;
                }
            }
            if !added {
                break;
            }
        }
    }
}

fn canon_def_path(record: &Record<'_>, text: &Text<'_, '_>, def: u32, out: &mut String) {
    if def == NONE {
        out.push_str("<none>");
        return;
    }
    let parent = record.def_parent(def);
    if parent == NONE {
        out.push_str(record.str(record.u32(S::DefKrate, def as usize)));
        return;
    }
    canon_def_path(record, text, parent, out);
    out.push_str("::");
    if DefKind::from_u8(record.def_kind(def)) == Some(DefKind::Impl) {
        let extra = record.def_extra(def);
        if extra != NONE && (extra as usize) < record.rows(S::ImplDef) {
            let imp = extra as usize;
            let tr = record.u32(S::ImplTrait, imp);
            out.push_str("{{impl:");
            if tr != NONE {
                canon_def_path(record, text, tr, out);
                let list = record.u32(S::ImplList, imp);
                if list != NONE && record.list_len(list) > 0 {
                    out.push('<');
                    for (at, arg) in record.list(list).enumerate() {
                        if at > 0 {
                            out.push_str(", ");
                        }
                        text.arg(out, arg);
                    }
                    out.push('>');
                }
                out.push_str(":for:");
            }
            text.ty(out, record.u32(S::ImplSelf, imp));
            out.push_str("}}");
            return;
        }
    }
    out.push_str(record.def_segment(def));
}

fn canon_def(record: &Record<'_>, text: &Text<'_, '_>, def: u32) -> String {
    let mut out = String::new();
    canon_def_path(record, text, def, &mut out);
    out
}

fn render_scalar(record: &Record<'_>, sc: u32, out: &mut String) {
    if sc == NONE {
        out.push('-');
        return;
    }
    let row = sc as usize;
    if row >= record.rows(S::ScPrim) {
        out.push('-');
        return;
    }
    let _ = write!(
        out,
        "({:x},{:x},{:x}..{:x})",
        record.u8(S::ScPrim, row),
        record.u8(S::ScFlags, row),
        record.u128(S::ScStart, row),
        record.u128(S::ScEnd, row)
    );
}

fn render_layout(record: &Record<'_>, row: usize, out: &mut String, depth: usize) {
    if row >= record.rows(S::LaySize) || depth > 8 {
        out.push_str("<lay>");
        return;
    }
    let _ = write!(
        out,
        "sz={} al={} repr={} fl={} f={} v={} ",
        record.u64(S::LaySize, row),
        record.u8(S::LayAlign, row),
        record.u8(S::LayRepr, row),
        record.u8(S::LayFlags, row),
        record.u8(S::LayFields, row),
        record.u8(S::LayVariants, row),
    );
    render_scalar(record, record.u32(S::LayScA, row), out);
    out.push('/');
    render_scalar(record, record.u32(S::LayScB, row), out);
    out.push_str(" ofs=[");
    for f in record.csr(S::LayFieldStart, row) {
        let _ = write!(out, "{}:{},", record.u64(S::FieldOffset, f), record.u32(S::FieldMemIndex, f));
    }
    out.push_str("] tag=");
    render_scalar(record, record.u32(S::LayTag, row), out);
    let _ = write!(
        out,
        " tf={} n={}:{}@{}:{} u={} vi={}",
        record.u32(S::LayTagField, row),
        record.u32(S::LayNicheLo, row),
        record.u32(S::LayNicheHi, row),
        record.u64(S::LayNicheOffset, row),
        record.u128(S::LayNicheStart, row),
        record.u32(S::LayUntagged, row),
        record.u32(S::LayVariantIndex, row),
    );
    out.push_str(" nsc=");
    render_scalar(record, record.u32(S::LayNicheScalar, row), out);
    let vars = record.csr(S::LayVariantStart, row);
    if !vars.is_empty() {
        out.push_str(" vars=[");
        for v in vars {
            let sub = record.u32(S::VariantLayout, v);
            if sub == NONE {
                out.push_str("-,");
            } else {
                render_layout(record, sub as usize, out, depth + 1);
                out.push(',');
            }
        }
        out.push(']');
    }
}

pub fn public_api_digest(record: &Record<'_>) -> Option<[u8; 32]> {
    for def in 0..record.defs() {
        let def_u32 = def as u32;
        if record.def_flags(def_u32) & DEF_FOREIGN == 0 && DefKind::from_u8(record.def_kind(def_u32)) == Some(DefKind::Macro) {
            return None;
        }
    }
    let mut walker = Walker::new(record);
    walker.run();

    let text = Text { record };
    let mut entries: Vec<String> = Vec::new();
    let mut layout_tys: BTreeSet<u32> = BTreeSet::new();

    for def in 0..record.defs() {
        let def_u32 = def as u32;
        if !walker.reachable[def] || !walker.is_local(def_u32) {
            continue;
        }
        let kind_u8 = record.def_kind(def_u32);
        let kind = DefKind::from_u8(kind_u8);
        let flags = record.def_flags(def_u32);
        let path = canon_def(record, &text, def_u32);
        let mut line = String::new();
        let _ = write!(line, "def {path} k={kind_u8} f={flags} name={}", record.def_name(def_u32));
        let gen_id = record.def_generics(def_u32);
        if gen_id != NONE {
            line.push_str(" gen=");
            text.generics(&mut line, gen_id);
        }
        let ty_id = record.def_type(def_u32);
        if ty_id != NONE {
            layout_tys.insert(ty_id);
            line.push_str(" ty=");
            text.ty(&mut line, ty_id);
        }
        let extra = record.def_extra(def_u32);
        if matches!(kind, Some(DefKind::Const | DefKind::AssocConst)) && extra != NONE {
            line.push_str(" mc=");
            text.mir_const(&mut line, extra);
        }
        entries.push(line);

        match kind {
            Some(DefKind::Struct | DefKind::Enum | DefKind::Union) if extra != NONE => {
                let adt = extra as usize;
                if adt < record.rows(S::AdtDef) {
                    let mut adt_line = String::new();
                    let _ = write!(
                        adt_line,
                        "adt {path} k={} r={}",
                        record.u8(S::AdtKind, adt),
                        record.u32(S::AdtRepr, adt)
                    );
                    for var in record.csr(S::AdtVariantStart, adt) {
                        let _ = write!(
                            adt_line,
                            " var({} d={} c={}",
                            record.str(record.u32(S::VarName, var)),
                            record.u128(S::VarDiscr, var),
                            record.u8(S::VarCtor, var)
                        );
                        for field in record.csr(S::VarFieldStart, var) {
                            let fty = record.u32(S::FieldTy, field);
                            layout_tys.insert(fty);
                            let _ = write!(
                                adt_line,
                                " fld({} v={} ",
                                record.str(record.u32(S::FieldName, field)),
                                record.u8(S::FieldVis, field)
                            );
                            text.ty(&mut adt_line, fty);
                            adt_line.push(')');
                        }
                        adt_line.push(')');
                    }
                    entries.push(adt_line);
                }
            }
            Some(DefKind::Trait) if extra != NONE => {
                let tr = extra as usize;
                if tr < record.rows(S::TraitDef) {
                    let mut tr_line = String::new();
                    let _ = write!(tr_line, "trait {path} f={}", record.u32(S::TraitFlags, tr));
                    let assoc_list = record.u32(S::TraitAssoc, tr);
                    if assoc_list != NONE {
                        for assoc_row in record.list(assoc_list) {
                            let ar = assoc_row as usize;
                            let _ = write!(
                                tr_line,
                                " a({} k={} f={})",
                                record.str(record.u32(S::AssocName, ar)),
                                record.u8(S::AssocKind, ar),
                                record.u8(S::AssocFlags, ar)
                            );
                        }
                    }
                    let vtable = record.u32(S::TraitVtable, tr);
                    if vtable != NONE {
                        tr_line.push_str(" vt=[");
                        for arg in record.list(vtable) {
                            text.arg(&mut tr_line, arg);
                            tr_line.push(',');
                        }
                        tr_line.push(']');
                    }
                    entries.push(tr_line);
                }
            }
            Some(DefKind::Impl) if extra != NONE => {
                let imp = extra as usize;
                if imp < record.rows(S::ImplDef) {
                    let tr_def = record.u32(S::ImplTrait, imp);
                    let mut imp_line = String::new();
                    let _ = write!(imp_line, "impl {path} f={}", record.u32(S::ImplFlags, imp));
                    let assoc_list = record.u32(S::ImplAssoc, imp);
                    if assoc_list != NONE {
                        let mut assoc_items: Vec<String> = Vec::new();
                        for assoc_row in record.list(assoc_list) {
                            let ar = assoc_row as usize;
                            let adef = record.u32(S::AssocDef, ar);
                            if tr_def != NONE || walker.reachable[adef as usize] {
                                let ti = record.u32(S::AssocTraitItem, ar);
                                assoc_items.push(format!(
                                    "{} k={} f={} ti={}",
                                    record.str(record.u32(S::AssocName, ar)),
                                    record.u8(S::AssocKind, ar),
                                    record.u8(S::AssocFlags, ar),
                                    if ti == NONE {
                                        "-".to_string()
                                    } else {
                                        canon_def(record, &text, ti)
                                    }
                                ));
                            }
                        }
                        assoc_items.sort();
                        for item in assoc_items {
                            imp_line.push_str(" a(");
                            imp_line.push_str(&item);
                            imp_line.push(')');
                        }
                    }
                    entries.push(imp_line);
                }
            }
            Some(DefKind::Mod) => {
                for row in record.children(def_u32) {
                    let cflags = record.u8(S::ChildFlags, row);
                    if cflags & (CHILD_PUBLIC | CHILD_REEXPORT) != 0 {
                        let res = record.u32(S::ChildRes, row);
                        let prim = record.u8(S::ChildPrim, row);
                        let target = if res == NONE {
                            "-".to_string()
                        } else {
                            canon_def(record, &text, res)
                        };
                        entries.push(format!(
                            "child {path} {} f={cflags} p={prim} -> {target}",
                            record.str(record.u32(S::ChildName, row))
                        ));
                    }
                }
            }
            _ => {}
        }

        if walker.mir_needed[def]
            && let Some(rows) = walker.mir_by_def.get(&def_u32)
        {
            for &row in rows {
                let mut mir_line = format!("mir {path} ");
                text.body(&mut mir_line, row);
                entries.push(mir_line);
            }
        }
    }

    for row in 0..record.rows(S::LayTy) {
        let ty = record.u32(S::LayTy, row);
        if ty == NONE {
            continue;
        }
        let include = layout_tys.contains(&ty)
            || (record.ty_kind(ty) == Ty::Adt && {
                let d = record.ty_ops(ty)[0];
                (d as usize) < walker.reachable.len() && walker.reachable[d as usize]
            });
        if include {
            let mut lay_line = String::from("lay ");
            text.ty(&mut lay_line, ty);
            lay_line.push(' ');
            render_layout(record, row, &mut lay_line, 0);
            entries.push(lay_line);
        }
    }

    for row in 0..record.rows(S::LangDef) {
        let name = record.str(record.u32(S::LangName, row));
        let def = record.u32(S::LangDef, row);
        entries.push(format!("lang {name} {}", canon_def(record, &text, def)));
    }

    for row in 0..record.rows(S::MonoDef) {
        let def = record.u32(S::MonoDef, row);
        let sym = record.str(record.u32(S::MonoSymbol, row));
        let unmangled = !sym.is_empty() && !sym.starts_with("_RN") && !sym.starts_with("_ZN");
        if unmangled || ((def as usize) < walker.reachable.len() && walker.reachable[def as usize]) {
            let mut mono_line = format!(
                "mono {} k={} s={} sym={sym}",
                canon_def(record, &text, def),
                record.u8(S::MonoKind, row),
                record.u8(S::MonoShim, row)
            );
            let list = record.u32(S::MonoList, row);
            if list != NONE {
                mono_line.push_str(" [");
                for arg in record.list(list) {
                    text.arg(&mut mono_line, arg);
                    mono_line.push(',');
                }
                mono_line.push(']');
            }
            entries.push(mono_line);
        }
    }

    entries.sort();
    let mut hasher = Sha256::new();
    hasher.field("schema", b"nanorust-export-public-api-v1");
    hasher.field("krate", record.krate().as_bytes());
    hasher.field("stable_crate_id", &record.stable_crate_id().to_le_bytes());
    hasher.field("entries", &(entries.len() as u64).to_le_bytes());
    for entry in &entries {
        hasher.field("e", entry.as_bytes());
    }
    Some(hasher.finish())
}
