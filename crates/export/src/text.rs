use crate::read::Record;
use crate::schema::{self, Const, NONE, Pred, Region, TAG_CONST, TAG_PRED, TAG_REGION, TAG_TY, Ty};
use crate::section::S;
use std::fmt::Write;

const INTS: [&str; 6] = ["isize", "i8", "i16", "i32", "i64", "i128"];
const UINTS: [&str; 6] = ["usize", "u8", "u16", "u32", "u64", "u128"];
const FLOATS: [&str; 4] = ["f16", "f32", "f64", "f128"];

pub struct Text<'r, 'a> {
    pub record: &'r Record<'a>,
}

impl Text<'_, '_> {
    pub fn arg(&self, out: &mut String, arg: u32) {
        let (tag, id) = schema::untag(arg);
        match tag {
            TAG_TY => self.ty(out, id),
            TAG_REGION => self.region(out, id),
            TAG_CONST => self.konst(out, id),
            TAG_PRED => self.pred(out, id),
            _ => unreachable!(),
        }
    }

    fn args(&self, out: &mut String, list: u32, open: &str, close: &str) {
        let r = self.record;
        if r.list_len(list) == 0 {
            return;
        }
        out.push_str(open);
        for (at, arg) in r.list(list).enumerate() {
            if at > 0 {
                out.push_str(", ");
            }
            self.arg(out, arg);
        }
        out.push_str(close);
    }

    fn def(&self, out: &mut String, def: u32) {
        if def == NONE {
            out.push_str("<none>");
        } else {
            self.record.def_path(def, out);
        }
    }

    pub fn region(&self, out: &mut String, region: u32) {
        let r = self.record;
        let row = region as usize;
        let a = r.u32(S::RegA, row);
        let b = r.u32(S::RegB, row);
        match r.u8(S::RegKind, row) {
            k if k == Region::Static as u8 => out.push_str("'static"),
            k if k == Region::Erased as u8 => out.push_str("'{erased}"),
            k if k == Region::EarlyParam as u8 => out.push_str(r.str(b)),
            k if k == Region::Bound as u8 => {
                let _ = write!(out, "'^{a}_{b}");
            }
            k => {
                let _ = write!(out, "'?{k}_{a}_{b}");
            }
        }
    }

    pub fn konst(&self, out: &mut String, konst: u32) {
        let r = self.record;
        let row = konst as usize;
        let a = r.u32(S::ConstA, row);
        let b = r.u32(S::ConstB, row);
        let list = r.u32(S::ConstList, row);
        match r.u8(S::ConstKind, row) {
            k if k == Const::Param as u8 => out.push_str(r.str(b)),
            k if k == Const::Leaf as u8 => {
                let _ = write!(out, "{}_", r.u128(S::ConstValue, row));
                self.ty(out, a);
            }
            k if k == Const::Branch as u8 => {
                out.push('{');
                self.args(out, list, "", "");
                out.push('}');
            }
            k if k == Const::Unevaluated as u8 => {
                out.push_str("const ");
                self.def(out, a);
                self.args(out, list, "::<", ">");
            }
            k => {
                let _ = write!(out, "const?{k}_{a}_{b}");
            }
        }
    }

    pub fn pred(&self, out: &mut String, pred: u32) {
        let r = self.record;
        let row = pred as usize;
        let kind = r.u8(S::PredKind, row);
        let def = r.u32(S::PredDef, row);
        let list = r.u32(S::PredList, row);
        let term = r.u32(S::PredTerm, row);
        let bound = r.u32(S::PredBound, row);
        if bound > 0 {
            let _ = write!(out, "for<{bound}> ");
        }
        let items: Vec<u32> = r.list(list).collect();
        match kind {
            k if k == Pred::Trait as u8 || k == Pred::HostEffect as u8 => {
                if let Some((&first, rest)) = items.split_first() {
                    self.arg(out, first);
                    out.push_str(": ");
                    if term == schema::POLARITY_NEGATIVE {
                        out.push('!');
                    }
                    self.def(out, def);
                    self.slice(out, rest);
                }
            }
            k if k == Pred::Projection as u8 => {
                out.push('<');
                if let Some((&first, rest)) = items.split_first() {
                    self.arg(out, first);
                    out.push_str(" as ");
                    let _ = rest;
                }
                self.def(out, def);
                out.push_str("> == ");
                self.arg(out, term);
                if items.len() > 1 {
                    self.slice(out, &items[1..]);
                }
            }
            k if k == Pred::TypeOutlives as u8 || k == Pred::RegionOutlives as u8 => {
                for (at, &item) in items.iter().enumerate() {
                    if at > 0 {
                        out.push_str(": ");
                    }
                    self.arg(out, item);
                }
            }
            k if k == Pred::ExTrait as u8 => {
                self.def(out, def);
                self.slice(out, &items);
            }
            k if k == Pred::ExProjection as u8 => {
                self.def(out, def);
                self.slice(out, &items);
                out.push_str(" = ");
                self.arg(out, term);
            }
            k if k == Pred::ExAuto as u8 => self.def(out, def),
            k => {
                let _ = write!(out, "pred?{k} ");
                self.def(out, def);
                self.slice(out, &items);
            }
        }
    }

    fn slice(&self, out: &mut String, items: &[u32]) {
        if items.is_empty() {
            return;
        }
        out.push('<');
        for (at, &item) in items.iter().enumerate() {
            if at > 0 {
                out.push_str(", ");
            }
            self.arg(out, item);
        }
        out.push('>');
    }

    pub fn ty(&self, out: &mut String, ty: u32) {
        let r = self.record;
        if ty == NONE {
            out.push_str("<none>");
            return;
        }
        let [a, b, c] = r.ty_ops(ty);
        let list = r.ty_list(ty);
        match r.ty_kind(ty) {
            Ty::Bool => out.push_str("bool"),
            Ty::Char => out.push_str("char"),
            Ty::Int => out.push_str(INTS[a as usize]),
            Ty::Uint => out.push_str(UINTS[a as usize]),
            Ty::Float => out.push_str(FLOATS[a as usize]),
            Ty::Str => out.push_str("str"),
            Ty::Never => out.push('!'),
            Ty::Adt | Ty::Foreign => {
                self.def(out, a);
                self.args(out, list, "<", ">");
            }
            Ty::Array => {
                out.push('[');
                self.ty(out, a);
                out.push_str("; ");
                self.konst(out, b);
                out.push(']');
            }
            Ty::Slice => {
                out.push('[');
                self.ty(out, a);
                out.push(']');
            }
            Ty::RawPtr => {
                out.push_str(if b == 1 { "*mut " } else { "*const " });
                self.ty(out, a);
            }
            Ty::Ref => {
                out.push('&');
                self.region(out, c);
                out.push(' ');
                if b == 1 {
                    out.push_str("mut ");
                }
                self.ty(out, a);
            }
            Ty::FnDef => {
                out.push_str("fn-item ");
                self.def(out, a);
                self.args(out, list, "::<", ">");
            }
            Ty::FnPtr => {
                if b > 0 {
                    let _ = write!(out, "for<{b}> ");
                }
                if a & schema::FN_PTR_UNSAFE != 0 {
                    out.push_str("unsafe ");
                }
                let abi = r.str(c);
                if abi != "Rust" {
                    let _ = write!(out, "extern \"{abi}\" ");
                }
                out.push_str("fn(");
                let items: Vec<u32> = r.list(list).collect();
                let (output, inputs) = items.split_last().expect("a fn signature has an output");
                for (at, &input) in inputs.iter().enumerate() {
                    if at > 0 {
                        out.push_str(", ");
                    }
                    self.arg(out, input);
                }
                if a & schema::FN_PTR_VARIADIC != 0 {
                    out.push_str(", ...");
                }
                out.push_str(") -> ");
                self.arg(out, *output);
            }
            Ty::Dynamic => {
                out.push_str("dyn ");
                for (at, pred) in r.list(list).enumerate() {
                    if at > 0 {
                        out.push_str(" + ");
                    }
                    self.arg(out, pred);
                }
                out.push_str(" + ");
                self.region(out, a);
            }
            Ty::Closure | Ty::CoroutineClosure | Ty::Coroutine | Ty::CoroutineWitness => {
                let _ = write!(out, "{{{:?} ", r.ty_kind(ty));
                self.def(out, a);
                self.args(out, list, "<", ">");
                out.push('}');
            }
            Ty::Tuple => {
                out.push('(');
                for (at, item) in r.list(list).enumerate() {
                    if at > 0 {
                        out.push_str(", ");
                    }
                    self.arg(out, item);
                }
                if r.list_len(list) == 1 {
                    out.push(',');
                }
                out.push(')');
            }
            Ty::Alias => {
                let items: Vec<u32> = r.list(list).collect();
                if a == schema::ALIAS_PROJECTION && !items.is_empty() {
                    out.push('<');
                    self.arg(out, items[0]);
                    out.push_str(" as ");
                    self.def(out, r.def_parent(b));
                    self.slice(out, &items[1..]);
                    out.push_str(">::");
                    out.push_str(r.def_name(b));
                } else {
                    let _ = write!(out, "alias{a} ");
                    self.def(out, b);
                    self.slice(out, &items);
                }
            }
            Ty::Param => out.push_str(r.str(b)),
            Ty::Bound => {
                let _ = write!(out, "^{a}_{b}");
            }
            kind => {
                let _ = write!(out, "{kind:?}");
            }
        }
    }
}

pub fn render(record: &Record, out: &mut String) {
    let text = Text { record };
    let r = record;
    let _ = writeln!(out, "crate {} {:016x}", r.krate(), r.stable_crate_id());
    for def in 0..r.defs() as u32 {
        let flags = r.def_flags(def);
        if flags & schema::DEF_FOREIGN != 0 {
            continue;
        }
        let _ = write!(out, "def {} kind={} flags={flags:#x}", r.def_path_string(def), r.def_kind(def));
        let generics = r.def_generics(def);
        if generics != NONE {
            out.push_str(" generics=[");
            text.generics(out, generics);
            out.push(']');
        }
        let ty = r.def_type(def);
        if ty != NONE {
            out.push_str(" type=");
            text.ty(out, ty);
        }
        out.push('\n');
    }
    for adt in 0..r.rows(S::AdtDef) {
        let _ = write!(
            out,
            "adt {} kind={} repr={:#x}",
            r.def_path_string(r.u32(S::AdtDef, adt)),
            r.u8(S::AdtKind, adt),
            r.u32(S::AdtRepr, adt)
        );
        for variant in r.csr(S::AdtVariantStart, adt) {
            let _ = write!(
                out,
                " | {}={}(",
                r.str(r.u32(S::VarName, variant)),
                r.u128(S::VarDiscr, variant) as i128
            );
            for field in r.csr(S::VarFieldStart, variant) {
                let _ = write!(out, "{}: ", r.str(r.u32(S::FieldName, field)));
                text.ty(out, r.u32(S::FieldTy, field));
                out.push_str(", ");
            }
            out.push(')');
        }
        out.push('\n');
    }
    for trait_row in 0..r.rows(S::TraitDef) {
        let _ = write!(
            out,
            "trait {} flags={:#x}",
            r.def_path_string(r.u32(S::TraitDef, trait_row)),
            r.u32(S::TraitFlags, trait_row)
        );
        for assoc in r.list(r.u32(S::TraitAssoc, trait_row)) {
            text.assoc(out, assoc as usize);
        }
        out.push('\n');
    }
    for imp in 0..r.rows(S::ImplDef) {
        let _ = write!(
            out,
            "impl {} flags={:#x} ",
            r.def_path_string(r.u32(S::ImplDef, imp)),
            r.u32(S::ImplFlags, imp)
        );
        let trait_def = r.u32(S::ImplTrait, imp);
        if trait_def != NONE {
            text.def(out, trait_def);
            let items: Vec<u32> = r.list(r.u32(S::ImplList, imp)).collect();
            text.slice(out, &items[1.min(items.len())..]);
            out.push_str(" for ");
        }
        text.ty(out, r.u32(S::ImplSelf, imp));
        for assoc in r.list(r.u32(S::ImplAssoc, imp)) {
            text.assoc(out, assoc as usize);
        }
        out.push('\n');
    }
    for lang in 0..r.rows(S::LangName) {
        let _ = writeln!(
            out,
            "lang {} = {}",
            r.str(r.u32(S::LangName, lang)),
            r.def_path_string(r.u32(S::LangDef, lang))
        );
    }
    for body in 0..r.rows(S::MirDef) {
        text.body(out, body);
    }
}

impl Text<'_, '_> {
    fn assoc(&self, out: &mut String, assoc: usize) {
        let r = self.record;
        let _ = write!(
            out,
            " | {}:{}:{:#x}",
            r.u8(S::AssocKind, assoc),
            r.str(r.u32(S::AssocName, assoc)),
            r.u8(S::AssocFlags, assoc)
        );
        let item = r.u32(S::AssocTraitItem, assoc);
        if item != NONE {
            out.push_str(" -> ");
            self.def(out, item);
        }
    }

    pub fn generics(&self, out: &mut String, generics: u32) {
        let r = self.record;
        let row = generics as usize;
        let parent = r.u32(S::GenParent, row);
        if parent != NONE {
            out.push_str("^ ");
        }
        for param in r.csr(S::GenParamStart, row) {
            let _ = write!(out, "{}:{}", r.u8(S::ParamKind, param), r.str(r.u32(S::ParamName, param)));
            let default = r.u32(S::ParamDefault, param);
            if default != NONE {
                out.push('=');
                self.arg(out, default);
            }
            out.push(' ');
        }
        let preds = r.u32(S::GenPreds, row);
        if r.list_len(preds) > 0 {
            out.push_str("where ");
            for (at, pred) in r.list(preds).enumerate() {
                if at > 0 {
                    out.push_str(", ");
                }
                self.arg(out, pred);
            }
        }
    }
}
