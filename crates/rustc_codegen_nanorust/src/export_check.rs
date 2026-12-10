use nanorust_export::schema::{self, NONE};
use nanorust_export::{Record, S};
use rustc_abi::{FieldsShape, Variants};
use rustc_hir::def_id::DefId;
use rustc_middle::ty::layout::{LayoutCx, LayoutOf};
use rustc_middle::ty::print::with_no_trimmed_paths;
use rustc_middle::ty::{self, GenericArgKind, Instance, Ty, TyCtxt, TypingEnv};
use rustc_span::def_id::DefPathHash;
use std::fmt::Write;

pub struct Mismatch {
    pub what: String,
    pub record: String,
    pub rustc: String,
}

pub struct Side<'tcx> {
    pub tys: Vec<Option<Ty<'tcx>>>,
    pub instances: Vec<Option<Instance<'tcx>>>,
}

pub struct Printer<'tcx> {
    pub tcx: TyCtxt<'tcx>,
}

const INTS: [&str; 6] = ["isize", "i8", "i16", "i32", "i64", "i128"];
const UINTS: [&str; 6] = ["usize", "u8", "u16", "u32", "u64", "u128"];

impl<'tcx> Printer<'tcx> {
    pub fn path(&self, out: &mut String, def: DefId) {
        out.push_str(self.tcx.crate_name(def.krate).as_str());
        out.push_str(&self.tcx.def_path(def).to_string_no_crate_verbose());
    }

    pub fn arg(&self, out: &mut String, arg: ty::GenericArg<'tcx>) {
        match arg.kind() {
            GenericArgKind::Type(ty) => self.ty(out, ty),
            GenericArgKind::Lifetime(region) => self.region(out, region),
            GenericArgKind::Const(konst) => self.konst(out, konst),
        }
    }

    pub fn args(&self, out: &mut String, args: &[ty::GenericArg<'tcx>], open: &str, close: &str) {
        if args.is_empty() {
            return;
        }
        out.push_str(open);
        for (at, &arg) in args.iter().enumerate() {
            if at > 0 {
                out.push_str(", ");
            }
            self.arg(out, arg);
        }
        out.push_str(close);
    }

    pub fn region(&self, out: &mut String, region: ty::Region<'tcx>) {
        match region.kind() {
            ty::ReStatic => out.push_str("'static"),
            ty::ReErased => out.push_str("'{erased}"),
            ty::ReEarlyParam(param) => out.push_str(param.name.as_str()),
            ty::ReBound(index, bound) => {
                let _ = write!(out, "'^{}_{}", bound_index(index), bound.var.as_u32());
            }
            ty::ReLateParam(_) => out.push_str("'?4_0_0"),
            ty::RePlaceholder(_) => out.push_str("'?5_0_0"),
            ty::ReVar(var) => {
                let _ = write!(out, "'?6_{}_0", var.as_u32());
            }
            ty::ReError(_) => out.push_str("'?7_0_0"),
        }
    }

    pub fn konst(&self, out: &mut String, konst: ty::Const<'tcx>) {
        match konst.kind() {
            ty::ConstKind::Param(param) => out.push_str(param.name.as_str()),
            ty::ConstKind::Value(value) => match value.valtree.try_to_leaf() {
                Some(leaf) => {
                    let _ = write!(out, "{}_", leaf.to_bits_unchecked());
                    self.ty(out, value.ty);
                }
                None => {
                    out.push('{');
                    let branches = value.valtree.try_to_branch().unwrap_or_default();
                    for (at, child) in branches.iter().enumerate() {
                        if at > 0 {
                            out.push_str(", ");
                        }
                        self.konst(out, child);
                    }
                    out.push('}');
                }
            },
            ty::ConstKind::Alias(_, alias) => {
                let def: DefId = match alias.kind {
                    ty::AliasConstKind::Projection { def_id } => def_id,
                    ty::AliasConstKind::InherentSelf { def_id } | ty::AliasConstKind::InherentImpl { def_id } => def_id,
                    ty::AliasConstKind::Free { def_id } => def_id,
                    ty::AliasConstKind::Anon { def_id } => def_id,
                };
                out.push_str("const ");
                self.path(out, def);
                let args: Vec<_> = alias.args.iter().collect();
                self.args(out, &args, "::<", ">");
            }
            ty::ConstKind::Bound(index, bound) => {
                let _ = write!(
                    out,
                    "const?{}_{}_{}",
                    schema::Const::Bound as u8,
                    bound_index(index),
                    bound.var.as_u32()
                );
            }
            ty::ConstKind::Expr(_) => {
                let _ = write!(out, "const?{}_0_0", schema::Const::Expr as u8);
            }
            ty::ConstKind::Error(_) => {
                let _ = write!(out, "const?{}_0_0", schema::Const::Error as u8);
            }
            ty::ConstKind::Placeholder(_) => {
                let _ = write!(out, "const?{}_0_0", schema::Const::Placeholder as u8);
            }
            ty::ConstKind::Infer(_) => {
                let _ = write!(out, "const?{}_0_0", schema::Const::Infer as u8);
            }
        }
    }

    fn term(&self, out: &mut String, term: ty::Term<'tcx>) {
        match term.kind() {
            ty::TermKind::Ty(ty) => self.ty(out, ty),
            ty::TermKind::Const(konst) => self.konst(out, konst),
        }
    }

    pub fn existential(&self, out: &mut String, pred: ty::PolyExistentialPredicate<'tcx>) {
        let bound = pred.bound_vars().len();
        if bound > 0 {
            let _ = write!(out, "for<{bound}> ");
        }
        match pred.skip_binder() {
            ty::ExistentialPredicate::Trait(trait_ref) => {
                self.path(out, trait_ref.def_id);
                let args: Vec<_> = trait_ref.args.iter().collect();
                self.args(out, &args, "<", ">");
            }
            ty::ExistentialPredicate::Projection(projection) => {
                self.path(out, projection.def_id);
                let args: Vec<_> = projection.args.iter().collect();
                self.args(out, &args, "<", ">");
                out.push_str(" = ");
                self.term(out, projection.term);
            }
            ty::ExistentialPredicate::AutoTrait(def) => self.path(out, def),
        }
    }

    pub fn ty(&self, out: &mut String, ty: Ty<'tcx>) {
        match *ty.kind() {
            ty::Bool => out.push_str("bool"),
            ty::Char => out.push_str("char"),
            ty::Int(int) => out.push_str(INTS[int as usize]),
            ty::Uint(uint) => out.push_str(UINTS[uint as usize]),
            ty::Float(float) => out.push_str(["f16", "f32", "f64", "f128"][float as usize]),
            ty::Str => out.push_str("str"),
            ty::Never => out.push('!'),
            ty::Adt(adt, args) => {
                self.path(out, adt.did());
                let args: Vec<_> = args.iter().collect();
                self.args(out, &args, "<", ">");
            }
            ty::Foreign(def) => self.path(out, def),
            ty::Array(element, len) => {
                out.push('[');
                self.ty(out, element);
                out.push_str("; ");
                self.konst(out, len);
                out.push(']');
            }
            ty::Slice(element) => {
                out.push('[');
                self.ty(out, element);
                out.push(']');
            }
            ty::RawPtr(pointee, mutability) => {
                out.push_str(if mutability.is_mut() { "*mut " } else { "*const " });
                self.ty(out, pointee);
            }
            ty::Ref(region, pointee, mutability) => {
                out.push('&');
                self.region(out, region);
                out.push(' ');
                if mutability.is_mut() {
                    out.push_str("mut ");
                }
                self.ty(out, pointee);
            }
            ty::FnDef(def, args) => {
                out.push_str("fn-item ");
                self.path(out, def);
                let args: Vec<_> = args.skip_binder().iter().collect();
                self.args(out, &args, "::<", ">");
            }
            ty::FnPtr(sig_tys, header) => {
                let bound = sig_tys.bound_vars().len();
                if bound > 0 {
                    let _ = write!(out, "for<{bound}> ");
                }
                if header.safety().is_unsafe() {
                    out.push_str("unsafe ");
                }
                let abi = format!("{}", header.abi());
                let abi = abi.trim_matches('"');
                if abi != "Rust" {
                    let _ = write!(out, "extern \"{abi}\" ");
                }
                out.push_str("fn(");
                let tys = sig_tys.skip_binder().inputs_and_output;
                let (output, inputs) = tys.split_last().expect("an output");
                for (at, &input) in inputs.iter().enumerate() {
                    if at > 0 {
                        out.push_str(", ");
                    }
                    self.ty(out, input);
                }
                if header.c_variadic() {
                    out.push_str(", ...");
                }
                out.push_str(") -> ");
                self.ty(out, *output);
            }
            ty::Dynamic(preds, region) => {
                out.push_str("dyn ");
                for (at, pred) in preds.iter().enumerate() {
                    if at > 0 {
                        out.push_str(" + ");
                    }
                    self.existential(out, pred);
                }
                out.push_str(" + ");
                self.region(out, region);
            }
            ty::Closure(def, args) => self.opaque(out, "Closure", def, args),
            ty::CoroutineClosure(def, args) => self.opaque(out, "CoroutineClosure", def, args),
            ty::Coroutine(def, args) => self.opaque(out, "Coroutine", def, args),
            ty::CoroutineWitness(def, args) => self.opaque(out, "CoroutineWitness", def, args),
            ty::Tuple(tys) => {
                out.push('(');
                for (at, item) in tys.iter().enumerate() {
                    if at > 0 {
                        out.push_str(", ");
                    }
                    self.ty(out, item);
                }
                if tys.len() == 1 {
                    out.push(',');
                }
                out.push(')');
            }
            ty::Alias(_, alias) => {
                let args: Vec<_> = alias.args.iter().collect();
                let (code, def): (u32, DefId) = match alias.kind {
                    ty::AliasTyKind::Projection { def_id } => (schema::ALIAS_PROJECTION, def_id),
                    ty::AliasTyKind::Inherent { def_id } => (schema::ALIAS_INHERENT, def_id),
                    ty::AliasTyKind::Opaque { def_id } => (schema::ALIAS_OPAQUE, def_id),
                    ty::AliasTyKind::Free { def_id } => (schema::ALIAS_FREE, def_id),
                };
                if code == schema::ALIAS_PROJECTION && !args.is_empty() {
                    out.push('<');
                    self.arg(out, args[0]);
                    out.push_str(" as ");
                    self.path(out, self.tcx.parent(def));
                    self.args(out, &args[1..], "<", ">");
                    out.push_str(">::");
                    if let Some(name) = self.tcx.opt_item_name(def) {
                        out.push_str(name.as_str());
                    }
                } else {
                    let _ = write!(out, "alias{code} ");
                    self.path(out, def);
                    self.args(out, &args, "<", ">");
                }
            }
            ty::Param(param) => out.push_str(param.name.as_str()),
            ty::Bound(index, bound) => {
                let _ = write!(out, "^{}_{}", bound_index(index), bound.var.as_u32());
            }
            ty::Pat(..) => out.push_str("Pat"),
            ty::UnsafeBinder(_) => out.push_str("UnsafeBinder"),
            ty::Placeholder(_) | ty::Infer(_) => out.push_str("Placeholder"),
            ty::Error(_) => out.push_str("Error"),
        }
    }

    pub fn clause(&self, out: &mut String, clause: ty::Clause<'tcx>) {
        let kind = clause.kind();
        let bound = kind.bound_vars().len();
        if bound > 0 {
            let _ = write!(out, "for<{bound}> ");
        }
        let other = |out: &mut String, code: schema::Pred, args: &[ty::GenericArg<'tcx>]| {
            let _ = write!(out, "pred?{} <none>", code as u8);
            self.args(out, args, "<", ">");
        };
        match kind.skip_binder() {
            ty::ClauseKind::Trait(predicate) => {
                let args: Vec<_> = predicate.trait_ref.args.iter().collect();
                self.arg(out, args[0]);
                out.push_str(": ");
                if matches!(predicate.polarity, ty::ClausePolarity::Negative) {
                    out.push('!');
                }
                self.path(out, predicate.trait_ref.def_id);
                self.args(out, &args[1..], "<", ">");
            }
            ty::ClauseKind::HostEffect(effect) => {
                let args: Vec<_> = effect.trait_ref.args.iter().collect();
                self.arg(out, args[0]);
                out.push_str(": ");
                self.path(out, effect.trait_ref.def_id);
                self.args(out, &args[1..], "<", ">");
            }
            ty::ClauseKind::Projection(projection) => {
                let args: Vec<_> = projection.projection_term.args.iter().collect();
                out.push('<');
                if let Some(&first) = args.first() {
                    self.arg(out, first);
                    out.push_str(" as ");
                }
                self.path(out, projection.projection_term.expect_projection_def_id());
                out.push_str("> == ");
                self.term(out, projection.term);
                if args.len() > 1 {
                    self.args(out, &args[1..], "<", ">");
                }
            }
            ty::ClauseKind::TypeOutlives(ty::OutlivesClause(ty, region)) => {
                self.ty(out, ty);
                out.push_str(": ");
                self.region(out, region);
            }
            ty::ClauseKind::RegionOutlives(ty::OutlivesClause(a, b)) => {
                self.region(out, a);
                out.push_str(": ");
                self.region(out, b);
            }
            ty::ClauseKind::ConstArgHasType(konst, ty) => other(out, schema::Pred::ConstArgHasType, &[konst.into(), ty.into()]),
            ty::ClauseKind::WellFormed(term) => {
                let arg: ty::GenericArg<'tcx> = match term.kind() {
                    ty::TermKind::Ty(ty) => ty.into(),
                    ty::TermKind::Const(konst) => konst.into(),
                };
                other(out, schema::Pred::WellFormed, &[arg])
            }
            ty::ClauseKind::ConstEvaluatable(konst) => other(out, schema::Pred::Other, &[konst.into()]),
            _ => other(out, schema::Pred::Other, &[]),
        }
    }

    pub fn generics(&self, out: &mut String, def: DefId) {
        let tcx = self.tcx;
        let generics = tcx.generics_of(def);
        if generics.parent.is_some() {
            out.push_str("^ ");
        }
        for param in &generics.own_params {
            let kind = match param.kind {
                ty::GenericParamDefKind::Lifetime => schema::PARAM_LIFETIME,
                ty::GenericParamDefKind::Type { .. } => schema::PARAM_TYPE,
                ty::GenericParamDefKind::Const { .. } => schema::PARAM_CONST,
            };
            let _ = write!(out, "{kind}:{}", param.name);
            match param.kind {
                ty::GenericParamDefKind::Type { has_default: true, .. }
                    if tcx.def_kind(param.def_id) == rustc_hir::def::DefKind::TyParam =>
                {
                    out.push('=');
                    self.ty(out, tcx.type_of(param.def_id).instantiate_identity().skip_normalization());
                }
                ty::GenericParamDefKind::Const { has_default: true, .. } => {
                    out.push('=');
                    self.konst(
                        out,
                        tcx.const_param_default(param.def_id).instantiate_identity().skip_normalization(),
                    );
                }
                _ => {}
            }
            out.push(' ');
        }
        let clauses = tcx.clauses_of(def).clauses;
        if !clauses.is_empty() {
            out.push_str("where ");
            for (at, &(clause, _)) in clauses.iter().enumerate() {
                if at > 0 {
                    out.push_str(", ");
                }
                self.clause(out, clause);
            }
        }
    }

    fn opaque(&self, out: &mut String, kind: &str, def: DefId, args: ty::GenericArgs<'tcx>) {
        let _ = write!(out, "{{{kind} ");
        self.path(out, def);
        let args: Vec<_> = args.iter().collect();
        self.args(out, &args, "<", ">");
        out.push('}');
    }
}

fn bound_index(index: ty::BoundVarIndexKind) -> u32 {
    match index {
        ty::BoundVarIndexKind::Bound(debruijn) => debruijn.as_u32(),
        ty::BoundVarIndexKind::Canonical => u32::MAX - 1,
    }
}

pub fn check<'tcx>(tcx: TyCtxt<'tcx>, bytes: &[u8], side: &Side<'tcx>, out: &mut Vec<Mismatch>) -> usize {
    let record = match Record::parse(bytes) {
        Ok(record) => record,
        Err(error) => {
            out.push(Mismatch {
                what: "parse".to_string(),
                record: error.to_string(),
                rustc: String::new(),
            });
            return 0;
        }
    };
    let printer = Printer { tcx };
    let text = nanorust_export::Text { record: &record };
    let mut compared = 0;
    let mut push = |what: String, record: String, rustc: String| {
        if record != rustc {
            out.push(Mismatch { what, record, rustc });
        }
    };
    for def in 0..record.defs() as u32 {
        let hash = record.def_hash(def);
        let path_hash = DefPathHash(rustc_data_structures::fingerprint::Fingerprint::new(
            (hash >> 64) as u64,
            hash as u64,
        ));
        let Some(def_id) = tcx.def_path_hash_to_def_id(path_hash) else {
            push(format!("def {def} hash"), record.def_path_string(def), "<no def>".to_string());
            continue;
        };
        let mut expected = String::new();
        printer.path(&mut expected, def_id);
        push(format!("def {def} path"), record.def_path_string(def), expected);
        push(
            format!("def {def} index"),
            format!("{:?}", record.find_def(hash)),
            format!("{:?}", Some(def)),
        );
        if record.def_flags(def) & schema::DEF_FOREIGN == 0 {
            if let Some((file, lo, hi)) = record.def_span(def)
                && let Some(local) = def_id.as_local()
            {
                let span = tcx.source_span(local).source_callsite();
                let expected = tcx.sess.source_map().span_to_snippet(span).unwrap_or_default();
                let actual = std::fs::read(file)
                    .ok()
                    .and_then(|bytes| {
                        bytes
                            .get(lo as usize..hi as usize)
                            .map(|slice| String::from_utf8_lossy(slice).into_owned())
                    })
                    .unwrap_or_default();
                push(format!("span {}", record.def_path_string(def)), actual, expected);
                compared += 1;
            }
            let generics = record.def_generics(def);
            if generics != NONE {
                let mut from_record = String::new();
                text.generics(&mut from_record, generics);
                let mut from_rustc = String::new();
                printer.generics(&mut from_rustc, def_id);
                push(format!("generics {}", record.def_path_string(def)), from_record, from_rustc);
                compared += 1;
            }
            let extra = record.def_extra(def);
            let kind = tcx.def_kind(def_id);
            if extra != NONE && matches!(kind, rustc_hir::def::DefKind::Const | rustc_hir::def::DefKind::AssocConst) {
                let mut from_record = String::new();
                text.mir_const(&mut from_record, extra);
                let mut from_rustc = String::new();
                if let Ok(value) = tcx.const_eval_poly(def_id) {
                    let ty = tcx.type_of(def_id).instantiate_identity().skip_normalization();
                    printer.mir_const(&mut from_rustc, rustc_middle::mir::Const::Val(value, ty));
                }
                push(format!("const {}", record.def_path_string(def)), from_record, from_rustc);
                compared += 1;
            }
            if extra != NONE && matches!(kind, rustc_hir::def::DefKind::AssocTy | rustc_hir::def::DefKind::OpaqueTy) {
                let mut from_record = String::new();
                for (at, pred) in record.list(extra).enumerate() {
                    if at > 0 {
                        from_record.push_str(", ");
                    }
                    text.arg(&mut from_record, pred);
                }
                let mut from_rustc = String::new();
                for (at, &(clause, _)) in tcx.explicit_item_bounds(def_id).skip_binder().iter().enumerate() {
                    if at > 0 {
                        from_rustc.push_str(", ");
                    }
                    printer.clause(&mut from_rustc, clause);
                }
                push(format!("bounds {}", record.def_path_string(def)), from_record, from_rustc);
                compared += 1;
            }
        }
        compared += 1;
    }
    let mut modules: Vec<u32> = (0..record.rows(S::ChildModule))
        .map(|row| record.u32(S::ChildModule, row))
        .collect();
    modules.dedup();
    for module in modules {
        let hash = record.def_hash(module);
        let path_hash = DefPathHash(rustc_data_structures::fingerprint::Fingerprint::new(
            (hash >> 64) as u64,
            hash as u64,
        ));
        let Some(def_id) = tcx.def_path_hash_to_def_id(path_hash) else {
            continue;
        };
        let mut from_record: Vec<String> = Vec::new();
        for row in record.children(module) {
            let res = record.u32(S::ChildRes, row);
            let target = if res == NONE {
                format!("prim{}", record.u8(S::ChildPrim, row))
            } else {
                record.def_path_string(res)
            };
            let name = record.str(record.u32(S::ChildName, row));
            from_record.push(format!("{name}={target}:{}", record.u8(S::ChildFlags, row) & schema::CHILD_PUBLIC));
            let found = record.child(module, name, record.u8(S::ChildFlags, row) & 14).is_some();
            if !found {
                push(format!("child lookup {name}"), "missing".to_string(), "found".to_string());
            }
        }
        let children = match def_id.as_local() {
            Some(local) => tcx.module_children_local(local),
            None => tcx.module_children(def_id),
        };
        let mut from_rustc: Vec<String> = Vec::new();
        for child in children {
            if !def_id.is_local() && !child.vis.is_public() {
                continue;
            }
            let target = match child.res {
                rustc_hir::def::Res::Def(_, def) => {
                    let mut path = String::new();
                    printer.path(&mut path, def);
                    path
                }
                rustc_hir::def::Res::PrimTy(prim) => {
                    let code = match prim {
                        rustc_hir::PrimTy::Bool => schema::PRIM_TY_BOOL,
                        rustc_hir::PrimTy::Char => schema::PRIM_TY_CHAR,
                        rustc_hir::PrimTy::Str => schema::PRIM_TY_STR,
                        rustc_hir::PrimTy::Int(int) => schema::PRIM_TY_INT + int as u8,
                        rustc_hir::PrimTy::Uint(uint) => schema::PRIM_TY_UINT + uint as u8,
                        rustc_hir::PrimTy::Float(float) => schema::PRIM_TY_FLOAT + float as u8,
                    };
                    format!("prim{code}")
                }
                _ => continue,
            };
            from_rustc.push(format!("{}={target}:{}", child.ident.name, child.vis.is_public() as u8));
        }
        from_record.sort();
        from_rustc.sort();
        push(
            format!("children {}", record.def_path_string(module)),
            from_record.join(" "),
            from_rustc.join(" "),
        );
        compared += 1;
    }
    for row in 0..record.rows(S::TraitDef) {
        let def = record.u32(S::TraitDef, row);
        let hash = record.def_hash(def);
        let path_hash = DefPathHash(rustc_data_structures::fingerprint::Fingerprint::new(
            (hash >> 64) as u64,
            hash as u64,
        ));
        let Some(def_id) = tcx.def_path_hash_to_def_id(path_hash) else {
            continue;
        };
        let from_record: Vec<String> = record
            .list(record.u32(S::TraitVtable, row))
            .map(|entry| record.def_path_string(entry))
            .collect();
        let from_rustc: Vec<String> = if tcx.is_dyn_compatible(def_id) {
            tcx.own_existential_vtable_entries(def_id)
                .iter()
                .map(|&entry| {
                    let mut path = String::new();
                    printer.path(&mut path, entry);
                    path
                })
                .collect()
        } else {
            Vec::new()
        };
        push(
            format!("vtable {}", record.def_path_string(def)),
            from_record.join(", "),
            from_rustc.join(", "),
        );
        let trait_def = tcx.trait_def(def_id);
        let flags = record.u32(S::TraitFlags, row);
        let expected = [
            tcx.trait_is_auto(def_id),
            trait_def.is_marker,
            trait_def.safety.is_unsafe(),
            tcx.is_dyn_compatible(def_id),
            trait_def.is_fundamental,
            trait_def.paren_sugar,
            trait_def.is_coinductive,
            trait_def.skip_array_during_method_dispatch,
            trait_def.skip_boxed_slice_during_method_dispatch,
            matches!(trait_def.constness, rustc_hir::Constness::Const { .. }),
            trait_def.deny_explicit_impl,
            matches!(trait_def.specialization_kind, ty::trait_def::TraitSpecializationKind::Marker),
            matches!(
                trait_def.specialization_kind,
                ty::trait_def::TraitSpecializationKind::AlwaysApplicable
            ),
        ];
        let rustc_flags: String = expected.iter().map(|&bit| if bit { '1' } else { '0' }).collect();
        let record_flags: String = (0..expected.len())
            .map(|bit| if flags & (1 << bit) != 0 { '1' } else { '0' })
            .collect();
        push(format!("trait flags {}", record.def_path_string(def)), record_flags, rustc_flags);
        compared += 1;
    }
    for def in 0..record.defs() as u32 {
        if record.def_flags(def) & schema::DEF_FOREIGN != 0 {
            continue;
        }
        let hash = record.def_hash(def);
        let path_hash = DefPathHash(rustc_data_structures::fingerprint::Fingerprint::new(
            (hash >> 64) as u64,
            hash as u64,
        ));
        let Some(def_id) = tcx.def_path_hash_to_def_id(path_hash) else {
            continue;
        };
        if !matches!(tcx.def_kind(def_id), rustc_hir::def::DefKind::Fn | rustc_hir::def::DefKind::AssocFn) {
            continue;
        }
        let flags = record.def_flags(def);
        let from_record = format!(
            "track_caller={} intrinsic={}",
            flags & schema::DEF_TRACK_CALLER != 0,
            flags & schema::DEF_INTRINSIC != 0
        );
        let track = tcx
            .codegen_fn_attrs(def_id)
            .flags
            .contains(rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags::TRACK_CALLER);
        let from_rustc = format!("track_caller={track} intrinsic={}", tcx.intrinsic(def_id).is_some());
        push(format!("flags {}", record.def_path_string(def)), from_record, from_rustc);
        compared += 1;
    }
    for row in 0..record.rows(S::ImplDef) {
        let trait_def = record.u32(S::ImplTrait, row);
        let hash = if trait_def == NONE { 0 } else { record.def_hash(trait_def) };
        let found = record.trait_impls(hash).any(|at| record.u32(S::ImplOrder, at) as usize == row);
        push(format!("impl index {row}"), found.to_string(), "true".to_string());
        compared += 1;
    }
    for (id, ty) in side.tys.iter().enumerate() {
        let Some(ty) = ty else {
            continue;
        };
        let mut from_record = String::new();
        text.ty(&mut from_record, id as u32);
        let mut from_rustc = String::new();
        printer.ty(&mut from_rustc, *ty);
        push(format!("type {id}"), from_record, from_rustc);
        compared += 1;
    }
    let cx = LayoutCx::new(tcx, TypingEnv::fully_monomorphized());
    let freeze = crate::env_flag("NANORUST_EXPORT_FREEZE");
    for row in 0..record.rows(S::LayTy) {
        let ty_id = record.u32(S::LayTy, row);
        if ty_id == NONE {
            continue;
        }
        let Some(ty) = side.tys.get(ty_id as usize).copied().flatten() else {
            push(format!("layout {row}"), format!("type {ty_id}"), "<no type>".to_string());
            continue;
        };
        let Ok(layout) = cx.layout_of(ty) else {
            push(format!("layout {row}"), "layout".to_string(), "<error>".to_string());
            continue;
        };
        let mut expected = String::new();
        let _ = write!(expected, "size={} align={}", layout.size.bytes(), layout.align.bytes());
        let mut actual = String::new();
        let _ = write!(
            actual,
            "size={} align={}",
            record.u64(S::LaySize, row),
            1u64 << record.u8(S::LayAlign, row)
        );
        if let FieldsShape::Arbitrary { offsets, .. } = &layout.fields {
            expected.push_str(" offsets=");
            for offset in offsets.iter() {
                let _ = write!(expected, "{},", offset.bytes());
            }
            actual.push_str(" offsets=");
            for at in record.csr(S::LayFieldStart, row) {
                let _ = write!(actual, "{},", record.u64(S::FieldOffset, at));
            }
        }
        if let Variants::Multiple { variants, tag_field, .. } = &layout.variants {
            let _ = write!(expected, " tag_field={}", tag_field.as_u32());
            let _ = write!(actual, " tag_field={}", record.u32(S::LayTagField, row));
            for (at, variant) in variants.iter().enumerate() {
                let _ = write!(expected, " v{at}=");
                for offset in variant.field_offsets.iter() {
                    let _ = write!(expected, "{},", offset.bytes());
                }
            }
            for (at, variant_row) in record.csr(S::LayVariantStart, row).enumerate() {
                let _ = write!(actual, " v{at}=");
                let variant_row = record.u32(S::VariantLayout, variant_row) as usize;
                for field in record.csr(S::LayFieldStart, variant_row) {
                    let _ = write!(actual, "{},", record.u64(S::FieldOffset, field));
                }
            }
        }
        let typing_env = TypingEnv::fully_monomorphized();
        let _ = write!(
            expected,
            " drop={} copy={} freeze={} unpin={}",
            ty.needs_drop(tcx, typing_env),
            tcx.type_is_copy_modulo_regions(typing_env, ty),
            freeze && ty.is_freeze(tcx, typing_env),
            freeze && ty.is_unpin(tcx, typing_env)
        );
        let flags = record.u8(S::LayFlags, row);
        let _ = write!(
            actual,
            " drop={} copy={} freeze={} unpin={}",
            flags & schema::LAYOUT_NEEDS_DROP != 0,
            flags & schema::LAYOUT_COPY != 0,
            flags & schema::LAYOUT_FREEZE != 0,
            flags & schema::LAYOUT_UNPIN != 0
        );
        let mut name = String::new();
        printer.ty(&mut name, ty);
        push(format!("layout {name}"), actual, expected);
        compared += 1;
    }
    for row in 0..record.rows(S::MirDef) {
        let def = record.u32(S::MirDef, row);
        let hash = record.def_hash(def);
        let path_hash = DefPathHash(rustc_data_structures::fingerprint::Fingerprint::new(
            (hash >> 64) as u64,
            hash as u64,
        ));
        let Some(def_id) = tcx.def_path_hash_to_def_id(path_hash) else {
            continue;
        };
        let flags = record.u32(S::MirFlags, row);
        let promoted = flags & !schema::MIR_UNSUPPORTED;
        let body = if promoted == schema::MIR_NOT_PROMOTED {
            tcx.optimized_mir(def_id)
        } else {
            &tcx.promoted_mir(def_id)[rustc_middle::mir::Promoted::from_u32(promoted - 1)]
        };
        let mut from_record = String::new();
        text.body(&mut from_record, row);
        let mut from_rustc = String::new();
        printer.body(&mut from_rustc, def_id, body, flags);
        if from_record != from_rustc {
            let line = from_record.lines().zip(from_rustc.lines()).position(|(a, b)| a != b).unwrap_or(0);
            push(
                format!("mir {} line {line}", record.def_path_string(def)),
                from_record.lines().nth(line).unwrap_or("").to_string(),
                from_rustc.lines().nth(line).unwrap_or("").to_string(),
            );
        }
        compared += 1;
    }
    for (row, instance) in side.instances.iter().enumerate() {
        let Some(instance) = instance else {
            continue;
        };
        let symbol = record.str(record.u32(S::MonoSymbol, row));
        push(
            format!("mono shim {symbol}"),
            schema::SHIM_NAMES[record.u8(S::MonoShim, row) as usize].to_string(),
            schema::SHIM_NAMES[crate::export_mir::instance_code(*instance).0 as usize].to_string(),
        );
        push(
            format!("mono {row}"),
            symbol.to_string(),
            tcx.symbol_name(*instance).name.to_string(),
        );
        compared += 1;
        let abi = record.u32(S::MonoAbi, row);
        if abi == NONE {
            continue;
        }
        let mut from_record = String::new();
        for arg in record.csr(S::AbiArgStart, abi as usize) {
            let layout = record.u32(S::ArgLayout, arg);
            let size = if layout == NONE {
                u64::MAX
            } else {
                record.u64(S::LaySize, layout as usize)
            };
            let _ = write!(from_record, "{}:{} ", record.u8(S::ArgMode, arg), size);
            for part in record.csr(S::ArgCastStart, arg) {
                let _ = write!(
                    from_record,
                    "@{}:{} ",
                    record.u64(S::CastOffset, part),
                    record.u8(S::CastType, part)
                );
            }
        }
        let _ = write!(from_record, "| {}", record.str(record.u32(S::MonoSig, row)));
        let fn_abi = crate::module::ModuleCx::new(tcx).fn_abi(*instance);
        let mut from_rustc = String::new();
        for arg in std::iter::once(&fn_abi.ret).chain(fn_abi.args.iter()) {
            let mode = match &arg.mode {
                rustc_target::callconv::PassMode::Ignore => schema::PASS_IGNORE,
                rustc_target::callconv::PassMode::Direct(_) => schema::PASS_DIRECT,
                rustc_target::callconv::PassMode::Pair(..) => schema::PASS_PAIR,
                rustc_target::callconv::PassMode::Cast { .. } => schema::PASS_CAST,
                rustc_target::callconv::PassMode::Indirect {
                    mode: rustc_target::callconv::IndirectMode::Pointer,
                    ..
                } => schema::PASS_INDIRECT,
                rustc_target::callconv::PassMode::Indirect { .. } => schema::PASS_INDIRECT_ON_STACK,
                rustc_target::callconv::PassMode::IndirectUnsized { .. } => schema::PASS_INDIRECT_UNSIZED,
            };
            let _ = write!(from_rustc, "{mode}:{} ", arg.layout.size.bytes());
            if let rustc_target::callconv::PassMode::Cast { cast, .. } = &arg.mode
                && let Ok(parts) = crate::abi::cast_parts(tcx, cast)
            {
                for (offset, ty) in parts {
                    let code = nanorust_ir::Type::ALL.iter().position(|candidate| *candidate == ty).unwrap_or(255);
                    let _ = write!(from_rustc, "@{offset}:{code} ");
                }
            }
        }
        let sig = with_no_trimmed_paths!(crate::abi::signature(tcx, fn_abi))
            .map(|sig| crate::export::sig_text(&sig))
            .unwrap_or_default();
        let _ = write!(from_rustc, "| {sig}");
        push(format!("abi {symbol}"), from_record, from_rustc);
        compared += 1;
    }
    compared
}
