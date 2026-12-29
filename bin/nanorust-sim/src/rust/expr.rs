use super::ast::{Expr, Int, Ty};
use nanorust_index::GrowableBitSet;
use nanorust_sim_core::Prng;

pub const ARRAY_LENGTH_MAX: u64 = 6;
pub const PLACE_DEPTH_MAX: u32 = 3;
pub const CONTAINER_LENGTH_MAX: u64 = 64;
pub const TRIES_MAX: u32 = 12;
pub const TAIL_SALT: u64 = 0x7a11_ca11_5eed_0001;
pub const TAIL_PER_MILLE: u64 = 400;
pub const BUILD_SALT: u64 = 0xb011_d5e7_7135_0001;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    Value,
    Ref,
    RefMut,
}

#[derive(Clone, Debug)]
pub struct Var {
    pub name: String,
    pub ty: Ty,
    pub access: Access,
    pub mutable: bool,
}

impl Var {
    pub fn value(name: impl Into<String>, ty: Ty, mutable: bool) -> Var {
        Var {
            name: name.into(),
            ty,
            access: Access::Value,
            mutable,
        }
    }

    pub fn root(&self) -> String {
        match self.access {
            Access::Value => self.name.clone(),
            Access::Ref | Access::RefMut => format!("(*{})", self.name),
        }
    }
}

#[derive(Clone, Debug)]
pub enum Param {
    Value(Ty),
    Ref(Ty),
    RefMut(Ty),
}

#[derive(Clone, Debug)]
pub struct Sig {
    pub name: String,
    pub depth_max: Option<u64>,
    pub params: Vec<Param>,
    pub ret: Ty,
    pub cost: u64,
    pub method_of: Option<usize>,
}

#[derive(Clone, Debug)]
pub struct Variant {
    pub fields: Vec<Ty>,
    pub named: bool,
}

#[derive(Clone, Copy, Debug)]
enum Step {
    Field(usize),
    TupleField(usize),
    Index(usize),
    Deref,
}

pub struct Gen {
    pub prng: Prng,
    pub structs: Vec<Vec<Ty>>,
    pub packed: GrowableBitSet<usize>,
    pub enums: Vec<Vec<Variant>>,
    pub traits: Vec<Vec<Ty>>,
    pub sigs: Vec<Sig>,
    pub scopes: Vec<Vec<Var>>,
    pub frozen: Vec<String>,
    pub hidden: Vec<String>,
    pub copy_only: bool,
    pub budget: u64,
    pub names: u64,
    pub h_ok: bool,
    pub overflow_checks: bool,
    pub panics: bool,
    pub int_weights: [u64; 12],
    pub scale: u64,
    pub corpus: bool,
    pub simd: bool,
    pub tail: bool,
    pub codegen_units: u32,
    pub debuginfo: u32,
    pub neon: Prng,
}

impl Gen {
    pub fn new(seed: u64) -> Gen {
        let mut prng = Prng::new(seed);
        let overflow_checks = prng.chance(500);
        let panics = prng.chance(300);
        let mut int_weights = [10, 5, 9, 10, 3, 6, 5, 5, 10, 8, 3, 3];
        for weight in int_weights.iter_mut() {
            *weight = prng.between(1, *weight * 2);
        }
        let scale = *prng.pick(&[1, 1, 1, 2, 3]);
        let corpus = prng.chance(700);
        if prng.chance(250) {
            int_weights[4] = 30;
            int_weights[10] = 30;
        }
        let simd = prng.chance(250);
        let tail = Prng::new(seed ^ TAIL_SALT).chance(TAIL_PER_MILLE);
        let mut build = Prng::new(seed ^ BUILD_SALT);
        let codegen_units = *build.pick(&[1, 1, 4, 16]);
        let debuginfo = *build.pick(&[0, 0, 1, 2]);
        Gen {
            prng,
            structs: Vec::new(),
            packed: GrowableBitSet::new_empty(),
            enums: Vec::new(),
            traits: Vec::new(),
            sigs: Vec::new(),
            scopes: Vec::new(),
            frozen: Vec::new(),
            hidden: Vec::new(),
            copy_only: false,
            budget: 0,
            names: 0,
            h_ok: false,
            overflow_checks,
            panics,
            int_weights,
            scale,
            corpus,
            simd,
            tail,
            codegen_units,
            debuginfo,
            neon: Prng::new(seed ^ super::neon::NEON_STREAM),
        }
    }

    pub fn fresh(&mut self, prefix: &str) -> String {
        self.names += 1;
        format!("{prefix}{}", self.names)
    }

    pub fn chance(&mut self, per_mille: u64) -> bool {
        self.prng.chance(per_mille)
    }

    pub fn between(&mut self, low: u64, high: u64) -> u64 {
        self.prng.between(low, high)
    }

    pub fn length(&mut self, low: u64, high: u64) -> usize {
        usize::try_from(self.prng.between(low, high)).expect("length fits usize")
    }

    pub fn consume(&mut self, cost: u64) -> bool {
        if cost > self.budget {
            return false;
        }
        self.budget -= cost;
        true
    }

    pub fn is_copy(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Int(_) | Ty::F32 | Ty::F64 | Ty::Bool | Ty::Char | Ty::NonZero(_) => true,
            Ty::Tuple(items) => items.iter().all(|item| self.is_copy(item)),
            Ty::Array(item, _) => self.is_copy(item),
            Ty::Struct(index) => self.structs[*index].iter().all(|field| self.is_copy(field)),
            Ty::Enum(index) => self.enums[*index]
                .iter()
                .all(|variant| variant.fields.iter().all(|field| self.is_copy(field))),
            Ty::Option(item) => self.is_copy(item),
            _ => false,
        }
    }

    pub fn is_ord(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Int(_) | Ty::Bool | Ty::Char | Ty::String | Ty::NonZero(_) => true,
            Ty::Tuple(items) => items.iter().all(|item| self.is_ord(item)),
            Ty::Array(item, _) | Ty::Option(item) | Ty::Vec(item) | Ty::Boxed(item) => self.is_ord(item),
            _ => false,
        }
    }

    pub fn is_value(&self, ty: &Ty) -> bool {
        !matches!(ty, Ty::Dyn(_) | Ty::Closure(_, _))
    }

    pub fn int(&mut self) -> Int {
        let weights = self.int_weights;
        Int::ALL[self.prng.weighted(&weights)]
    }

    pub fn ty(&mut self, depth: u32) -> Ty {
        let structs = if self.structs.is_empty() { 0 } else { 6 };
        let enums = if self.enums.is_empty() { 0 } else { 6 };
        let nested = if depth == 0 { 0 } else { 1 };
        let weights = [
            45,
            3,
            5,
            5,
            3,
            4 * nested,
            5 * nested,
            structs,
            enums,
            4 * nested,
            2 * nested,
            5 * nested,
            4,
            2 * nested,
            2 * nested,
            2,
        ];
        match self.prng.weighted(&weights) {
            0 => Ty::Int(self.int()),
            1 => Ty::F32,
            2 => Ty::F64,
            3 => Ty::Bool,
            4 => Ty::Char,
            5 => {
                let length = self.between(1, 3);
                Ty::Tuple((0..length).map(|_| self.ty(depth - 1)).collect())
            }
            6 => {
                if self.chance(150) {
                    let length = self.length(8, 32);
                    return Ty::Array(Box::new(Ty::Int(self.int())), length);
                }
                let length = self.length(1, ARRAY_LENGTH_MAX);
                Ty::Array(Box::new(self.ty(depth - 1)), length)
            }
            7 => Ty::Struct(self.prng.index(self.structs.len())),
            8 => Ty::Enum(self.prng.index(self.enums.len())),
            9 => Ty::Option(Box::new(self.ty(depth - 1))),
            10 => Ty::Boxed(Box::new(self.ty(depth - 1))),
            11 => Ty::Vec(Box::new(self.ty(depth - 1))),
            12 => Ty::String,
            13 => Ty::BTreeMap(self.int(), Box::new(self.ty(depth - 1))),
            14 => Ty::HashMap(self.int(), Box::new(self.ty(depth - 1))),
            _ => Ty::NonZero(self.int()),
        }
    }

    pub fn int_value(&mut self, int: Int) -> i128 {
        let bits = int.bits();
        let raw: u128 = match self.prng.weighted(&[6, 6, 3, 3, 3, 4, 6, 3]) {
            0 => u128::from(self.prng.below(4)),
            1 => u128::from(self.prng.below(100)),
            2 => u128::MAX,
            3 => 1u128 << (bits - 1),
            4 => (1u128 << (bits - 1)).wrapping_sub(1),
            5 => (1u128 << self.prng.below(u64::from(bits)))
                .wrapping_add(u128::from(self.prng.below(3)))
                .wrapping_sub(1),
            6 => u128::from(self.prng.next_u64()) | (u128::from(self.prng.next_u64()) << 64),
            _ => u128::MAX - u128::from(self.prng.below(5)),
        };
        let masked = if bits == 128 { raw } else { raw & ((1u128 << bits) - 1) };
        if !int.signed() {
            return if bits == 128 { (masked >> 1) as i128 } else { masked as i128 };
        }
        if bits < 128 && masked >> (bits - 1) == 1 {
            (masked as i128) - (1i128 << bits)
        } else {
            masked as i128
        }
    }

    pub fn int_literal(&mut self, int: Int) -> Expr {
        if int == Int::U128 && self.chance(300) {
            let value = u128::from(self.prng.next_u64()) | (u128::from(self.prng.next_u64()) << 64);
            return Expr::atom(Ty::Int(int), format!("{value:#x}u128"));
        }
        let value = self.int_value(int);
        if value >= 0 && self.chance(150) {
            return Expr::atom(Ty::Int(int), format!("{value:#x}{}", int.name()));
        }
        Expr::atom(Ty::Int(int), int_text(int, value))
    }

    pub fn small_literal(&mut self, int: Int, high: u64) -> Expr {
        Expr::atom(Ty::Int(int), format!("{}{}", self.prng.below(high + 1), int.name()))
    }

    pub fn float_literal(&mut self, ty: &Ty) -> Expr {
        let suffix = if *ty == Ty::F32 { "f32" } else { "f64" };
        let text = match self.prng.weighted(&[6, 2, 4, 2, 2, 2, 2, 1, 10]) {
            0 => format!("{}.0_{suffix}", self.prng.below(10)),
            1 => format!("(-0.0_{suffix})"),
            2 => format!("{}.{}_{suffix}", self.prng.below(1000), self.prng.below(100)),
            3 => format!("{suffix}::MAX"),
            4 => format!("{suffix}::MIN_POSITIVE"),
            5 => format!("{suffix}::INFINITY"),
            6 => format!("{suffix}::NEG_INFINITY"),
            7 => format!("{suffix}::NAN"),
            _ => {
                let mantissa = self.prng.below(100_000);
                let exponent = i64::try_from(self.prng.below(60)).expect("small") - 30;
                if self.chance(400) {
                    format!("(-{mantissa}.5e{exponent}_{suffix})")
                } else {
                    format!("{mantissa}.25e{exponent}_{suffix}")
                }
            }
        };
        Expr::atom(ty.clone(), text)
    }

    pub fn char_literal(&mut self) -> Expr {
        let choices = [
            "'a'",
            "'Z'",
            "'0'",
            "' '",
            "'\\n'",
            "'\\u{e9}'",
            "'\\u{3b1}'",
            "'\\u{1f600}'",
            "'~'",
            "'\\0'",
        ];
        Expr::atom(Ty::Char, *self.prng.pick(&choices))
    }

    pub fn string_literal(&mut self) -> String {
        let choices = [
            "",
            "a",
            "hello",
            "ab-cd-ef",
            "x y z",
            "\\u{e9}t\\u{e9}",
            "MiXeD",
            "0123456789",
            "--",
            "\\u{1f600}!",
        ];
        format!("\"{}\"", self.prng.pick(&choices))
    }

    pub fn literal(&mut self, ty: &Ty) -> Expr {
        match ty {
            Ty::Int(int) => self.int_literal(*int),
            Ty::F32 | Ty::F64 => self.float_literal(ty),
            Ty::Bool => Expr::atom(Ty::Bool, if self.chance(500) { "true" } else { "false" }),
            Ty::Char => self.char_literal(),
            Ty::Tuple(items) => {
                let parts: Vec<Expr> = items.iter().map(|item| self.literal(item)).collect();
                tuple_expr(ty, parts)
            }
            Ty::Array(item, length) => {
                if self.is_copy(item) && (*length > 10 || self.chance(500)) {
                    let element = self.literal(item);
                    Expr::op(ty.clone(), format!("[$0; {length}]"), vec![element])
                } else {
                    let parts: Vec<Expr> = (0..*length).map(|_| self.literal(item)).collect();
                    list_expr(ty, "[", "]", parts)
                }
            }
            Ty::Struct(index) => {
                let fields = self.structs[*index].clone();
                let parts: Vec<Expr> = fields.iter().map(|field| self.literal(field)).collect();
                struct_expr(ty, *index, parts)
            }
            Ty::Enum(index) => {
                let variants = self.enums[*index].clone();
                let choice = self.prng.index(variants.len());
                let parts: Vec<Expr> = variants[choice].fields.iter().map(|field| self.literal(field)).collect();
                variant_expr(ty, *index, choice, &variants[choice], parts)
            }
            Ty::Option(item) => {
                if self.chance(500) {
                    Expr::atom(ty.clone(), format!("Option::<{}>::None", item.name()))
                } else {
                    let inner = self.literal(item);
                    Expr::op(ty.clone(), "Some($0)", vec![inner])
                }
            }
            Ty::Boxed(item) => {
                let inner = self.literal(item);
                Expr::op(ty.clone(), "Box::new($0)", vec![inner])
            }
            Ty::Vec(item) => {
                if self.chance(300) {
                    Expr::atom(ty.clone(), format!("Vec::<{}>::new()", item.name()))
                } else {
                    let count = self.between(1, 4);
                    let parts: Vec<Expr> = (0..count).map(|_| self.literal(item)).collect();
                    list_expr(ty, "vec![", "]", parts)
                }
            }
            Ty::String => Expr::atom(Ty::String, format!("String::from({})", self.string_literal())),
            Ty::BTreeMap(key, value) => {
                if self.chance(500) {
                    Expr::atom(ty.clone(), format!("BTreeMap::<{}, {}>::new()", key.name(), value.name()))
                } else {
                    let k = self.int_literal(*key);
                    let v = self.literal(value);
                    Expr::op(ty.clone(), "BTreeMap::from([($0, $1)])", vec![k, v])
                }
            }
            Ty::HashMap(key, value) => {
                let k = self.int_literal(*key);
                let v = self.literal(value);
                Expr::op(
                    ty.clone(),
                    format!("{{ let mut m: {} = FMap::default(); m.insert($0, $1); m }}", ty.name()),
                    vec![k, v],
                )
            }
            Ty::NonZero(int) => {
                if self.chance(500) {
                    Expr::atom(ty.clone(), format!("NonZero::<{}>::MIN", int.name()))
                } else {
                    Expr::atom(
                        ty.clone(),
                        format!("NonZero::<{}>::new({}).unwrap()", int.name(), self.prng.between(1, 100)),
                    )
                }
            }
            Ty::Dyn(_) | Ty::Closure(_, _) => unreachable!("no literal of {}", ty.name()),
        }
    }

    pub fn visible(&self) -> Vec<Var> {
        let mut vars: Vec<Var> = Vec::new();
        for scope in &self.scopes {
            for var in scope {
                vars.retain(|existing| existing.name != var.name);
                if self.hidden.contains(&var.name) {
                    continue;
                }
                if self.copy_only && (!self.is_copy(&var.ty) || var.access == Access::RefMut) {
                    continue;
                }
                vars.push(var.clone());
            }
        }
        vars
    }

    pub fn writable(&self, var: &Var) -> bool {
        let declared = match var.access {
            Access::Value => var.mutable,
            Access::Ref => false,
            Access::RefMut => true,
        };
        declared && !self.frozen.contains(&var.name) && !self.copy_only
    }

    fn walk(&self, ty: &Ty, want: &Ty, depth: u32, writable: bool, path: &mut Vec<Step>, out: &mut Vec<Vec<Step>>) {
        if ty == want {
            out.push(path.clone());
        }
        if depth == 0 {
            return;
        }
        match ty {
            Ty::Tuple(items) => {
                for (index, item) in items.iter().enumerate() {
                    path.push(Step::TupleField(index));
                    self.walk(item, want, depth - 1, writable, path, out);
                    path.pop();
                }
            }
            Ty::Struct(index) => {
                if writable && self.packed.contains(*index) {
                    return;
                }
                for (field, item) in self.structs[*index].iter().enumerate() {
                    path.push(Step::Field(field));
                    self.walk(item, want, depth - 1, writable, path, out);
                    path.pop();
                }
            }
            Ty::Array(item, length) => {
                path.push(Step::Index(*length));
                self.walk(item, want, depth - 1, writable, path, out);
                path.pop();
            }
            Ty::Boxed(item) => {
                path.push(Step::Deref);
                self.walk(item, want, depth - 1, writable, path, out);
                path.pop();
            }
            _ => {}
        }
    }

    pub fn place(&mut self, want: &Ty, writable: bool) -> Option<Expr> {
        let vars = self.visible();
        let mut candidates: Vec<(Var, Vec<Step>)> = Vec::new();
        for var in vars {
            if !self.is_value(&var.ty) {
                continue;
            }
            if writable && !self.writable(&var) {
                continue;
            }
            let mut paths = Vec::new();
            self.walk(&var.ty, want, PLACE_DEPTH_MAX, writable, &mut Vec::new(), &mut paths);
            for path in paths {
                candidates.push((var.clone(), path));
            }
        }
        if candidates.is_empty() {
            return None;
        }
        let (var, path) = candidates[self.prng.index(candidates.len())].clone();
        let mut text = var.root();
        let mut arguments = Vec::new();
        let mut crossed_packed = false;
        let mut current = var.ty.clone();
        for step in path {
            match (&current, step) {
                (Ty::Struct(index), Step::Field(field)) => {
                    crossed_packed |= self.packed.contains(*index);
                    current = self.structs[*index][field].clone();
                }
                (Ty::Tuple(items), Step::TupleField(field)) => current = items[field].clone(),
                (Ty::Array(item, _), Step::Index(_)) | (Ty::Boxed(item), Step::Deref) => current = (**item).clone(),
                _ => {}
            }
            match step {
                Step::Field(index) => text = format!("{text}.f{index}"),
                Step::TupleField(index) => text = format!("{text}.{index}"),
                Step::Deref => text = format!("(*{text})"),
                Step::Index(length) => {
                    if arguments.len() >= 9 || self.chance(400) {
                        text = format!("{text}[{}]", self.prng.below(length as u64));
                    } else {
                        let slot = arguments.len();
                        let int = self.int();
                        let index = self.expr(&Ty::Int(int), 1);
                        let modulus = if self.panics && self.chance(30) { length + 1 } else { length };
                        text = format!("{text}[(${slot}) as usize % {modulus}]");
                        arguments.push(index);
                    }
                }
            }
        }
        if crossed_packed {
            text = format!("{{ {text} }}");
        }
        Some(Expr::op(want.clone(), text, arguments))
    }

    pub fn read(&mut self, ty: &Ty) -> Option<Expr> {
        let place = self.place(ty, false)?;
        if self.is_copy(ty) {
            Some(place)
        } else {
            Some(Expr::op(ty.clone(), "$0.clone()", vec![place]))
        }
    }

    pub fn leaf(&mut self, ty: &Ty) -> Expr {
        if *ty == Ty::u64() && self.h_ok && self.chance(100) {
            return Expr::atom(Ty::u64(), "({ *h })");
        }
        if self.chance(650)
            && let Some(read) = self.read(ty)
        {
            return read;
        }
        self.literal(ty)
    }

    pub fn expr(&mut self, ty: &Ty, depth: u32) -> Expr {
        if depth == 0 || self.chance(200) {
            return self.leaf(ty);
        }
        for _ in 0..TRIES_MAX {
            let made = match self.prng.weighted(&[70, 4, 3, 4, 3, 3, 2, 2, 3, 2]) {
                0 => self.specific(ty, depth),
                1 => self.if_expr(ty, depth),
                2 => self.call_expr(ty, depth),
                3 => self.block_expr(ty, depth),
                4 => self.match_int_expr(ty, depth),
                5 => self.match_enum_expr(ty, depth),
                6 => self.closure_call(ty, depth),
                7 => self.method_expr(ty, depth),
                8 => {
                    if *ty == Ty::u64() {
                        self.trait_expr(depth)
                    } else {
                        None
                    }
                }
                _ => self.by_value_expr(ty, depth),
            };
            if let Some(made) = made {
                return made;
            }
        }
        self.leaf(ty)
    }

    fn specific(&mut self, ty: &Ty, depth: u32) -> Option<Expr> {
        match ty {
            Ty::Int(int) => self.int_expr(*int, depth),
            Ty::F32 | Ty::F64 => self.float_expr(ty, depth),
            Ty::Bool => self.bool_expr(depth),
            Ty::Char => self.char_expr(depth),
            Ty::Tuple(items) => {
                if items.len() == 2 && self.chance(200) {
                    let swapped = Ty::Tuple(vec![items[1].clone(), items[0].clone()]);
                    let inner = self.expr(&swapped, depth - 1);
                    return Some(Expr::op(ty.clone(), "g_swap(&$0)", vec![inner]));
                }
                let parts: Vec<Expr> = items.iter().map(|item| self.expr(item, depth - 1)).collect();
                Some(tuple_expr(ty, parts))
            }
            Ty::Array(item, length) => self.array_expr(ty, item, *length, depth),
            Ty::Struct(index) => {
                let fields = self.structs[*index].clone();
                let parts: Vec<Expr> = fields.iter().map(|field| self.expr(field, depth - 1)).collect();
                Some(struct_expr(ty, *index, parts))
            }
            Ty::Enum(index) => {
                let variants = self.enums[*index].clone();
                let choice = self.prng.index(variants.len());
                let parts: Vec<Expr> = variants[choice].fields.iter().map(|field| self.expr(field, depth - 1)).collect();
                Some(variant_expr(ty, *index, choice, &variants[choice], parts))
            }
            Ty::Option(item) => self.option_expr(ty, item, depth),
            Ty::Boxed(item) => {
                let inner = self.expr(item, depth - 1);
                Some(Expr::op(ty.clone(), "Box::new($0)", vec![inner]))
            }
            Ty::Vec(item) => self.vec_expr(ty, item, depth),
            Ty::String => self.string_expr(depth),
            Ty::BTreeMap(key, value) => {
                let source = self.collection_source(*key, depth)?;
                let v = self.expr(value, depth - 1);
                Some(Expr::op(
                    ty.clone(),
                    "{ let v = $1; $0.map(|k| (k, v.clone())).collect::<BTreeMap<_, _>>() }",
                    vec![source, v],
                ))
            }
            Ty::HashMap(key, value) => {
                let source = self.collection_source(*key, depth)?;
                let v = self.expr(value, depth - 1);
                Some(Expr::op(
                    ty.clone(),
                    "{ let v = $1; $0.map(|k| (k, v.clone())).collect::<FMap<_, _>>() }",
                    vec![source, v],
                ))
            }
            Ty::NonZero(int) => Some(self.nonzero_expr(*int, depth)),
            Ty::Dyn(_) | Ty::Closure(_, _) => None,
        }
    }

    fn if_expr(&mut self, ty: &Ty, depth: u32) -> Option<Expr> {
        let condition = self.expr(&Ty::Bool, depth - 1);
        let then = self.expr(ty, depth - 1);
        let otherwise = self.expr(ty, depth - 1);
        Some(Expr::op(ty.clone(), "(if $0 { $1 } else { $2 })", vec![condition, then, otherwise]))
    }

    fn block_expr(&mut self, ty: &Ty, depth: u32) -> Option<Expr> {
        let bound = self.ty(1);
        let init = self.expr(&bound, depth - 1);
        let name = self.fresh("b");
        self.scopes.push(vec![Var::value(name.clone(), bound.clone(), false)]);
        let body = self.expr(ty, depth - 1);
        self.scopes.pop();
        Some(Expr::op(
            ty.clone(),
            format!("{{ let {name}: {} = $0; $1 }}", bound.name()),
            vec![init, body],
        ))
    }

    fn match_int_expr(&mut self, ty: &Ty, depth: u32) -> Option<Expr> {
        let int = self.int();
        let scrutinee = self.expr(&Ty::Int(int), depth - 1);
        let a = self.expr(ty, depth - 1);
        let b = self.expr(ty, depth - 1);
        let c = self.expr(ty, depth - 1);
        let low = 1 + self.prng.below(5);
        let high = low + self.prng.below(20);
        let negative = if int.signed() { " | -3..=-1" } else { "" };
        Some(Expr::op(
            ty.clone(),
            format!("(match $0 {{ 0 => $1, {low}..={high}{negative} => $2, _ => $3 }})"),
            vec![scrutinee, a, b, c],
        ))
    }

    fn match_enum_expr(&mut self, ty: &Ty, depth: u32) -> Option<Expr> {
        if self.enums.is_empty() {
            return None;
        }
        let index = self.prng.index(self.enums.len());
        let variants = self.enums[index].clone();
        let scrutinee = self.expr(&Ty::Enum(index), depth - 1);
        let mut template = String::from("(match $0 {");
        let mut arguments = vec![scrutinee];
        let wildcard = variants.len() > 1 && self.chance(300);
        let arms = if wildcard { variants.len() - 1 } else { variants.len() };
        for (choice, variant) in variants.iter().enumerate().take(arms) {
            let mut scope = Vec::new();
            let pattern = self.variant_pattern(index, choice, variant, &mut scope);
            self.scopes.push(scope);
            let arm = self.expr(ty, depth - 1);
            self.scopes.pop();
            let slot = arguments.len();
            if slot > 9 {
                return None;
            }
            template.push_str(&format!(" {pattern} => ${slot},"));
            arguments.push(arm);
        }
        if wildcard {
            let arm = self.expr(ty, depth - 1);
            let slot = arguments.len();
            if slot > 9 {
                return None;
            }
            template.push_str(&format!(" _ => ${slot},"));
            arguments.push(arm);
        }
        template.push_str(" })");
        Some(Expr::op(ty.clone(), template, arguments))
    }

    pub fn variant_pattern(&mut self, index: usize, choice: usize, variant: &Variant, scope: &mut Vec<Var>) -> String {
        let mut bindings = Vec::new();
        for (field, field_ty) in variant.fields.iter().enumerate() {
            if self.chance(250) {
                bindings.push(if variant.named { format!("f{field}: _") } else { "_".to_string() });
                continue;
            }
            let name = self.fresh("m");
            scope.push(Var::value(name.clone(), field_ty.clone(), false));
            bindings.push(if variant.named { format!("f{field}: {name}") } else { name });
        }
        if variant.fields.is_empty() {
            format!("E{index}::V{choice}")
        } else if variant.named {
            format!("E{index}::V{choice} {{ {} }}", bindings.join(", "))
        } else {
            format!("E{index}::V{choice}({})", bindings.join(", "))
        }
    }

    pub fn call_arguments(&mut self, sig: &Sig, depth: u32, first_slot: usize) -> Option<(String, Vec<Expr>)> {
        let mut parts = Vec::new();
        let mut arguments = Vec::new();
        if let Some(depth_max) = sig.depth_max {
            parts.push(format!("{}", self.prng.below(depth_max + 1)));
        }
        for param in &sig.params {
            let slot = first_slot + arguments.len();
            if slot > 9 {
                return None;
            }
            match param {
                Param::Value(ty) => {
                    arguments.push(self.expr(ty, depth.saturating_sub(1)));
                    parts.push(format!("${slot}"));
                }
                Param::Ref(ty) => {
                    if self.chance(500)
                        && let Some(place) = self.place(ty, false)
                    {
                        arguments.push(place);
                        parts.push(format!("&${slot}"));
                    } else {
                        arguments.push(self.expr(ty, depth.saturating_sub(1)));
                        parts.push(format!("&{{ ${slot} }}"));
                    }
                }
                Param::RefMut(_) => return None,
            }
        }
        parts.push("h".to_string());
        Some((parts.join(", "), arguments))
    }

    fn call_expr(&mut self, ty: &Ty, depth: u32) -> Option<Expr> {
        if !self.h_ok {
            return None;
        }
        let candidates: Vec<Sig> = self
            .sigs
            .iter()
            .filter(|sig| sig.ret == *ty && sig.method_of.is_none() && sig.cost <= self.budget)
            .filter(|sig| !sig.params.iter().any(|param| matches!(param, Param::RefMut(_))))
            .cloned()
            .collect();
        if candidates.is_empty() {
            return None;
        }
        let sig = candidates[self.prng.index(candidates.len())].clone();
        let (text, arguments) = self.call_arguments(&sig, depth, 0)?;
        if !self.consume(sig.cost) {
            return None;
        }
        Some(Expr::op(ty.clone(), format!("{}({text})", sig.name), arguments))
    }

    fn method_expr(&mut self, ty: &Ty, depth: u32) -> Option<Expr> {
        if !self.h_ok {
            return None;
        }
        let candidates: Vec<Sig> = self
            .sigs
            .iter()
            .filter(|sig| sig.ret == *ty && sig.method_of.is_some() && sig.cost <= self.budget)
            .cloned()
            .collect();
        if candidates.is_empty() {
            return None;
        }
        let sig = candidates[self.prng.index(candidates.len())].clone();
        let receiver_ty = Ty::Struct(sig.method_of.expect("method"));
        let receiver = match self.place(&receiver_ty, false) {
            Some(place) if self.chance(700) => place,
            _ => self.expr(&receiver_ty, depth - 1),
        };
        let (text, mut arguments) = self.call_arguments(&sig, depth, 1)?;
        if !self.consume(sig.cost) {
            return None;
        }
        arguments.insert(0, receiver);
        Some(Expr::op(ty.clone(), format!("$0.{}({text})", sig.name), arguments))
    }

    fn closure_call(&mut self, ty: &Ty, depth: u32) -> Option<Expr> {
        let candidates: Vec<Var> = self
            .visible()
            .into_iter()
            .filter(|var| matches!(&var.ty, Ty::Closure(_, result) if **result == *ty))
            .collect();
        if candidates.is_empty() {
            if *ty == Ty::u64() {
                return self.apply_expr(depth);
            }
            return None;
        }
        let var = candidates[self.prng.index(candidates.len())].clone();
        let Ty::Closure(argument, _) = &var.ty else {
            unreachable!("closure")
        };
        let argument = self.expr(argument, depth - 1);
        Some(Expr::op(ty.clone(), format!("{}($0)", var.name), vec![argument]))
    }

    pub fn closure_body(&mut self, param: &str, param_ty: &Ty, result: &Ty, depth: u32) -> Expr {
        let saved_h = self.h_ok;
        let saved_copy = self.copy_only;
        self.h_ok = false;
        self.copy_only = true;
        self.scopes.push(vec![Var::value(param, param_ty.clone(), false)]);
        let body = self.expr(result, depth);
        self.scopes.pop();
        self.h_ok = saved_h;
        self.copy_only = saved_copy;
        body
    }

    fn apply_expr(&mut self, depth: u32) -> Option<Expr> {
        let name = self.fresh("a");
        let body = self.closure_body(&name, &Ty::u64(), &Ty::u64(), depth - 1);
        let argument = self.expr(&Ty::u64(), depth - 1);
        Some(Expr::op(
            Ty::u64(),
            format!("g_apply(move |{name}: u64| -> u64 {{ $0 }}, $1)"),
            vec![body, argument],
        ))
    }

    fn int_operand(&mut self, int: Int, depth: u32) -> Expr {
        self.expr(&Ty::Int(int), depth - 1)
    }

    fn int_expr(&mut self, int: Int, depth: u32) -> Option<Expr> {
        let ty = Ty::Int(int);
        let bits = int.bits();
        let plain = if self.overflow_checks { 1 } else { 8 };
        let signed = if int.signed() { 3 } else { 0 };
        let unsigned = if int.signed() { 0 } else { 3 };
        let weights = [
            12, 10, 8, plain, 8, 6, 6, 4, 6, 4, 4, signed, unsigned, 6, 3, 3, 10, 3, 3, 4, 3, 4, 3, 3, 2, 2,
        ];
        let choice = self.prng.weighted(&weights);
        let a = self.int_operand(int, depth);
        let made = match choice {
            0 => {
                let b = self.int_operand(int, depth);
                let op = self.prng.pick(&["wrapping_add", "wrapping_sub", "wrapping_mul"]);
                Expr::op(ty, format!("$0.{op}($1)"), vec![a, b])
            }
            1 => {
                let b = self.int_operand(int, depth);
                let op = self.prng.pick(&["&", "|", "^"]);
                Expr::op(ty, format!("($0 {op} $1)"), vec![a, b])
            }
            2 => {
                let amount = self.int();
                let b = self.int_operand(amount, depth);
                let op = self.prng.pick(&["<<", ">>"]);
                Expr::op(ty, format!("($0 {op} ($1 & {}))", bits - 1), vec![a, b])
            }
            3 => {
                let b = self.int_operand(int, depth);
                let op = self.prng.pick(&["+", "-", "*"]);
                Expr::op(ty, format!("($0 {op} $1)"), vec![a, b])
            }
            4 => {
                let b = self.int_operand(int, depth);
                let op = self
                    .prng
                    .pick(&["wrapping_div", "wrapping_rem", "wrapping_div_euclid", "wrapping_rem_euclid"]);
                Expr::op(ty, format!("$0.{op}($1 | 1)"), vec![a, b])
            }
            5 => {
                let b = self.int_operand(int, depth);
                let c = self.int_operand(int, depth);
                let op = self
                    .prng
                    .pick(&["checked_add", "checked_sub", "checked_mul", "checked_div", "checked_rem"]);
                Expr::op(ty, format!("$0.{op}($1).unwrap_or($2)"), vec![a, b, c])
            }
            6 => {
                let b = self.int_operand(int, depth);
                let op = self
                    .prng
                    .pick(&["saturating_add", "saturating_sub", "saturating_mul", "min", "max"]);
                Expr::op(ty, format!("$0.{op}($1)"), vec![a, b])
            }
            7 => {
                let b = self.int_operand(int, depth);
                let op = self.prng.pick(&["overflowing_add", "overflowing_sub", "overflowing_mul"]);
                if self.chance(300) {
                    Expr::op(ty, format!("($0.{op}($1).1 as {})", int.name()), vec![a, b])
                } else {
                    Expr::op(ty, format!("$0.{op}($1).0"), vec![a, b])
                }
            }
            8 => {
                let op = self
                    .prng
                    .pick(&["(!$0)", "$0.wrapping_neg()", "$0.swap_bytes()", "$0.reverse_bits()", "$0.to_be()"]);
                Expr::op(ty, op.to_string(), vec![a])
            }
            9 => {
                let op = self
                    .prng
                    .pick(&["count_ones", "count_zeros", "leading_zeros", "trailing_zeros", "leading_ones"]);
                Expr::op(ty, format!("($0.{op}() as {})", int.name()), vec![a])
            }
            10 => {
                let b = self.int_operand(Int::U32, depth);
                let op = self.prng.pick(&["rotate_left", "rotate_right", "wrapping_shl", "wrapping_shr"]);
                Expr::op(ty, format!("$0.{op}($1)"), vec![a, b])
            }
            11 => {
                let op = self.prng.pick(&[
                    "$0.wrapping_abs()",
                    "$0.signum()",
                    "($0.unsigned_abs() as $T)",
                    "$0.saturating_neg()",
                ]);
                Expr::op(ty, op.replace("$T", int.name()), vec![a])
            }
            12 => {
                let op = self.prng.pick(&[
                    "($0.is_power_of_two() as $T)",
                    "$0.checked_next_power_of_two().unwrap_or(1)",
                    "($0.checked_ilog2().unwrap_or(0) as $T)",
                ]);
                Expr::op(ty, op.replace("$T", int.name()), vec![a])
            }
            13 => {
                let from = match self.prng.weighted(&[10, 2, 2, 2, 2]) {
                    0 => Ty::Int(self.int()),
                    1 => Ty::F32,
                    2 => Ty::F64,
                    3 => Ty::Bool,
                    _ => Ty::Char,
                };
                let inner = self.expr(&from, depth - 1);
                if from == Ty::Bool && self.chance(500) {
                    Expr::op(ty, format!("{}::from($0)", int.name()), vec![inner])
                } else {
                    Expr::op(ty, format!("($0 as {})", int.name()), vec![inner])
                }
            }
            14 => {
                let other = self.int();
                let b = self.int_operand(other, depth);
                let c = self.int_operand(other, depth);
                Expr::op(ty, format!("($0.abs_diff($1) as {})", int.name()), vec![b, c])
            }
            15 => {
                let b = self.int_operand(Int::U32, depth);
                Expr::op(ty, "$0.wrapping_pow($1 % 9)", vec![a, b])
            }
            16 => {
                let from = self.ty(2);
                let inner = self.expr(&from, depth - 1);
                Expr::op(ty, format!("(($0).hsh() as {})", int.name()), vec![inner])
            }
            17 => {
                let other = self.int();
                let b = self.int_operand(other, depth);
                Expr::op(ty, format!("{}::try_from($0).unwrap_or($1)", int.name()), vec![b, a])
            }
            18 => {
                let low = self.int_value(int);
                let high = self.int_value(int);
                let (low, high) = if low <= high { (low, high) } else { (high, low) };
                Expr::op(ty, format!("$0.clamp({}, {})", int_text(int, low), int_text(int, high)), vec![a])
            }
            19 => return self.fold_expr(int, depth),
            20 => {
                let item = self.ty(1);
                let collection = if self.chance(500) {
                    Ty::Vec(Box::new(item))
                } else {
                    let length = self.length(1, ARRAY_LENGTH_MAX);
                    Ty::Array(Box::new(item), length)
                };
                let source = match self.place(&collection, false) {
                    Some(place) => place,
                    None => self.expr(&collection, depth - 1),
                };
                Expr::op(ty, format!("($0.len() as {})", int.name()), vec![source])
            }
            21 => {
                if !self.panics {
                    return None;
                }
                let b = self.int_operand(int, depth);
                let op = self.prng.pick(&["/", "%"]);
                Expr::op(ty, format!("($0 {op} $1)"), vec![a, b])
            }
            22 => {
                let b = self.int_operand(int, depth);
                Expr::op(ty, "g_max($0, $1)", vec![a, b])
            }
            24 => {
                let other = self.int();
                let inner = self.nonzero_expr(other, depth - 1);
                Expr::op(ty, format!("($0.get() as {})", int.name()), vec![inner])
            }
            25 => {
                let fieldless: Vec<usize> = (0..self.enums.len())
                    .filter(|index| self.enums[*index].iter().all(|variant| variant.fields.is_empty()))
                    .collect();
                if fieldless.is_empty() {
                    return None;
                }
                let index = fieldless[self.prng.index(fieldless.len())];
                let inner = self.expr(&Ty::Enum(index), depth - 1);
                Expr::op(ty, format!("($0 as {})", int.name()), vec![inner])
            }
            _ => {
                if self.chance(500) {
                    let bytes = Ty::Array(Box::new(Ty::Int(Int::U8)), (bits / 8) as usize);
                    let inner = self.expr(&bytes, depth - 1);
                    let op = self.prng.pick(&["from_le_bytes", "from_be_bytes", "from_ne_bytes"]);
                    Expr::op(ty, format!("{}::{op}($0)", int.name()), vec![inner])
                } else {
                    let op = self.prng.pick(&["to_le_bytes", "to_be_bytes"]);
                    Expr::op(
                        ty,
                        format!("($0.{op}().iter().fold(0u64, |acc, b| mix(acc, *b as u64)) as {})", int.name()),
                        vec![a],
                    )
                }
            }
        };
        Some(made)
    }

    pub fn collection_source(&mut self, int: Int, depth: u32) -> Option<Expr> {
        let ty = Ty::Int(int);
        match self.prng.weighted(&[4, 3, 3]) {
            0 => {
                let length = self.prng.below(CONTAINER_LENGTH_MAX / 2);
                let start = self.small_literal(int, 20);
                Some(Expr::op(ty, format!("($0..$0 + {length})"), vec![start]))
            }
            1 => {
                let length = self.length(1, ARRAY_LENGTH_MAX);
                let array = Ty::Array(Box::new(ty.clone()), length);
                let source = match self.place(&array, false) {
                    Some(place) => place,
                    None => self.expr(&array, depth.saturating_sub(1)),
                };
                Some(Expr::op(ty, "$0.iter().copied()", vec![source]))
            }
            _ => {
                let vec = Ty::Vec(Box::new(ty.clone()));
                let source = match self.place(&vec, false) {
                    Some(place) => place,
                    None => self.expr(&vec, depth.saturating_sub(1)),
                };
                Some(Expr::op(ty, "$0.iter().copied()", vec![source]))
            }
        }
    }

    pub fn iterator(&mut self, int: Int, depth: u32) -> Option<Expr> {
        let ty = Ty::Int(int);
        let mut iterator = self.collection_source(int, depth)?;
        if self.chance(250) {
            iterator = Expr::op(ty.clone(), "$0.rev()", vec![iterator]);
        }
        let adaptors = self.prng.below(3);
        for _ in 0..adaptors {
            iterator = match self.prng.weighted(&[5, 4, 2, 2, 2, 2, 2, 2, 2]) {
                0 => {
                    let name = self.fresh("x");
                    let body = self.closure_body(&name, &ty, &ty, 2);
                    Expr::op(ty.clone(), format!("$0.map(|{name}| $1)"), vec![iterator, body])
                }
                1 => {
                    let name = self.fresh("x");
                    let body = self.closure_body(&name, &ty, &Ty::Bool, 2);
                    Expr::op(ty.clone(), format!("$0.filter(|&{name}| $1)"), vec![iterator, body])
                }
                2 => Expr::op(ty.clone(), format!("$0.skip({})", self.prng.below(4)), vec![iterator]),
                3 => Expr::op(ty.clone(), format!("$0.take({})", self.prng.below(8)), vec![iterator]),
                4 => Expr::op(ty.clone(), format!("$0.step_by({})", self.between(1, 3)), vec![iterator]),
                5 => Expr::op(
                    ty.clone(),
                    format!("$0.enumerate().map(|(i, x)| x ^ (i as {}))", int.name()),
                    vec![iterator],
                ),
                6 => {
                    let other = self.collection_source(int, depth)?;
                    Expr::op(ty.clone(), "$0.zip($1).map(|(a, b)| a.wrapping_add(b))", vec![iterator, other])
                }
                7 => {
                    let other = self.collection_source(int, depth)?;
                    Expr::op(ty.clone(), "$0.chain($1)", vec![iterator, other])
                }
                _ => {
                    let name = self.fresh("x");
                    let body = self.closure_body(&name, &ty, &Ty::Bool, 2);
                    let op = self.prng.pick(&["take_while", "skip_while"]);
                    Expr::op(ty.clone(), format!("$0.{op}(|&{name}| $1)"), vec![iterator, body])
                }
            };
        }
        Some(iterator)
    }

    fn fold_expr(&mut self, int: Int, depth: u32) -> Option<Expr> {
        let ty = Ty::Int(int);
        let iterator = self.iterator(int, depth)?;
        let sums = if self.panics || !self.overflow_checks { 2 } else { 0 };
        let made = match self.prng.weighted(&[5, 3, 3, 3, sums, 2]) {
            0 => {
                let init = self.int_literal(int);
                let op = self.prng.pick(&["wrapping_add", "wrapping_mul", "wrapping_sub", "max", "min"]);
                Expr::op(ty, format!("$0.fold($1, |a, x| a.{op}(x))"), vec![iterator, init])
            }
            1 => Expr::op(ty, format!("($0.count() as {})", int.name()), vec![iterator]),
            2 => {
                let fallback = self.int_literal(int);
                let op = self.prng.pick(&["max", "min", "last"]);
                Expr::op(ty, format!("$0.{op}().unwrap_or($1)"), vec![iterator, fallback])
            }
            3 => {
                let name = self.fresh("x");
                let body = self.closure_body(&name, &ty, &Ty::Bool, 2);
                Expr::op(
                    ty,
                    format!("($0.position(|{name}| $1).unwrap_or(77) as {})", int.name()),
                    vec![iterator, body],
                )
            }
            4 => {
                let op = self.prng.pick(&["sum", "product"]);
                Expr::op(ty, format!("$0.{op}::<{}>()", int.name()), vec![iterator])
            }
            _ => {
                let fallback = self.int_literal(int);
                Expr::op(
                    ty,
                    format!("$0.nth({}).unwrap_or($1)", self.prng.below(5)),
                    vec![iterator, fallback],
                )
            }
        };
        Some(made)
    }

    fn float_expr(&mut self, ty: &Ty, depth: u32) -> Option<Expr> {
        let name = ty.name();
        let a = self.expr(ty, depth - 1);
        let made = match self.prng.weighted(&[10, 4, 6, 3, 3, 5, 2, 2, 3]) {
            0 => {
                let b = self.expr(ty, depth - 1);
                let op = self.prng.pick(&["+", "-", "*", "/", "%"]);
                Expr::op(ty.clone(), format!("($0 {op} $1)"), vec![a, b])
            }
            1 => {
                let op = self.prng.pick(&[
                    "sqrt",
                    "abs",
                    "floor",
                    "ceil",
                    "round",
                    "trunc",
                    "fract",
                    "signum",
                    "recip",
                    "round_ties_even",
                ]);
                Expr::op(ty.clone(), format!("$0.{op}()"), vec![a])
            }
            2 => {
                let from = Ty::Int(self.int());
                let inner = self.expr(&from, depth - 1);
                Expr::op(ty.clone(), format!("($0 as {name})"), vec![inner])
            }
            3 => {
                let other = if *ty == Ty::F32 { Ty::F64 } else { Ty::F32 };
                let inner = self.expr(&other, depth - 1);
                Expr::op(ty.clone(), format!("($0 as {name})"), vec![inner])
            }
            4 => {
                let b = self.expr(ty, depth - 1);
                let c = self.expr(ty, depth - 1);
                Expr::op(ty.clone(), "$0.mul_add($1, $2)", vec![a, b, c])
            }
            5 => {
                let b = self.expr(ty, depth - 1);
                let op = self.prng.pick(&["min", "max"]);
                Expr::op(
                    ty.clone(),
                    format!("{{ let m = $0.{op}($1); if m == 0.0 {{ 0.0 }} else {{ m }} }}"),
                    vec![a, b],
                )
            }
            6 => Expr::op(ty.clone(), "(-$0)", vec![a]),
            7 => {
                let bits = if *ty == Ty::F32 { Int::U32 } else { Int::U64 };
                let inner = self.expr(&Ty::Int(bits), depth - 1);
                Expr::op(ty.clone(), format!("{name}::from_bits($0)"), vec![inner])
            }
            _ => {
                let sign = if self.chance(500) { "-1.0" } else { "1.0" };
                Expr::op(ty.clone(), format!("$0.copysign({sign})"), vec![a])
            }
        };
        Some(made)
    }

    fn bool_expr(&mut self, depth: u32) -> Option<Expr> {
        let made = match self.prng.weighted(&[10, 4, 5, 5, 3, 3, 2, 3, 3]) {
            0 => {
                let operand = if self.chance(800) {
                    Ty::Int(self.int())
                } else {
                    self.prng.pick(&[Ty::F64, Ty::F32, Ty::Char]).clone()
                };
                let a = self.expr(&operand, depth - 1);
                let b = self.expr(&operand, depth - 1);
                let op = self.prng.pick(&["<", "<=", ">", ">=", "==", "!="]);
                Expr::op(Ty::Bool, format!("($0 {op} $1)"), vec![a, b])
            }
            1 => {
                let operand = self.ty(2);
                let a = self.expr(&operand, depth - 1);
                let b = self.expr(&operand, depth - 1);
                let op = self.prng.pick(&["==", "!="]);
                Expr::op(Ty::Bool, format!("($0 {op} $1)"), vec![a, b])
            }
            2 => {
                let a = self.expr(&Ty::Bool, depth - 1);
                let b = self.expr(&Ty::Bool, depth - 1);
                let op = self.prng.pick(&["&&", "||", "^", "&", "|"]);
                Expr::op(Ty::Bool, format!("($0 {op} $1)"), vec![a, b])
            }
            3 => {
                let a = self.expr(&Ty::Bool, depth - 1);
                Expr::op(Ty::Bool, "(!$0)", vec![a])
            }
            4 => {
                let float = if self.chance(500) { Ty::F32 } else { Ty::F64 };
                let a = self.expr(&float, depth - 1);
                let op = self.prng.pick(&["is_nan", "is_finite", "is_infinite", "is_normal", "is_subnormal"]);
                Expr::op(Ty::Bool, format!("$0.{op}()"), vec![a])
            }
            5 => {
                let int = self.int();
                let a = self.expr(&Ty::Int(int), depth - 1);
                let b = self.expr(&Ty::Int(int), depth - 1);
                let op = self
                    .prng
                    .pick(&["checked_add($1).is_none()", "overflowing_sub($1).1", "checked_mul($1).is_some()"]);
                Expr::op(Ty::Bool, format!("$0.{op}"), vec![a, b])
            }
            6 => {
                let a = self.expr(&Ty::Char, depth - 1);
                let op = self
                    .prng
                    .pick(&["is_alphabetic", "is_ascii_digit", "is_whitespace", "is_uppercase", "is_ascii"]);
                Expr::op(Ty::Bool, format!("$0.{op}()"), vec![a])
            }
            7 => {
                let int = self.int();
                let iterator = self.iterator(int, depth)?;
                let name = self.fresh("x");
                let body = self.closure_body(&name, &Ty::Int(int), &Ty::Bool, 2);
                let op = self.prng.pick(&["any", "all"]);
                Expr::op(Ty::Bool, format!("$0.{op}(|{name}| $1)"), vec![iterator, body])
            }
            _ => {
                let item = self.ty(1);
                let a = self.expr(&Ty::Option(Box::new(item)), depth - 1);
                let op = self.prng.pick(&["is_some", "is_none"]);
                Expr::op(Ty::Bool, format!("$0.{op}()"), vec![a])
            }
        };
        Some(made)
    }

    fn char_expr(&mut self, depth: u32) -> Option<Expr> {
        let made = match self.prng.weighted(&[3, 3, 3, 2, 2]) {
            0 => {
                let a = self.expr(&Ty::Int(Int::U32), depth - 1);
                Expr::op(Ty::Char, "char::from_u32($0).unwrap_or('?')", vec![a])
            }
            1 => {
                let a = self.expr(&Ty::Int(Int::U8), depth - 1);
                Expr::op(Ty::Char, "char::from($0)", vec![a])
            }
            2 => {
                let a = self.expr(&Ty::Char, depth - 1);
                let op = self.prng.pick(&["to_ascii_uppercase", "to_ascii_lowercase"]);
                Expr::op(Ty::Char, format!("$0.{op}()"), vec![a])
            }
            3 => {
                let a = self.expr(&Ty::Int(Int::U32), depth - 1);
                Expr::op(Ty::Char, "char::from_digit($0 % 16, 16).unwrap_or('#')", vec![a])
            }
            _ => {
                let a = self.expr(&Ty::String, depth - 1);
                Expr::op(Ty::Char, "$0.chars().rev().next().unwrap_or('_')", vec![a])
            }
        };
        Some(made)
    }

    fn array_expr(&mut self, ty: &Ty, item: &Ty, length: usize, depth: u32) -> Option<Expr> {
        let listed = if length > 10 { 0 } else { 5 };
        match self.prng.weighted(&[listed, 3, 2]) {
            0 => {
                let parts: Vec<Expr> = (0..length).map(|_| self.expr(item, depth - 1)).collect();
                Some(list_expr(ty, "[", "]", parts))
            }
            1 => {
                let name = self.fresh("i");
                let body = self.closure_body(&name, &Ty::usize(), item, depth - 1);
                Some(Expr::op(
                    ty.clone(),
                    format!("std::array::from_fn::<{}, {length}, _>(|{name}| $0)", item.name()),
                    vec![body],
                ))
            }
            _ => {
                if !self.is_copy(item) {
                    return None;
                }
                let element = self.expr(item, depth - 1);
                Some(Expr::op(ty.clone(), format!("[$0; {length}]"), vec![element]))
            }
        }
    }

    fn option_expr(&mut self, ty: &Ty, item: &Ty, depth: u32) -> Option<Expr> {
        match self.prng.weighted(&[4, 2, 3, 2, 2]) {
            0 => {
                let inner = self.expr(item, depth - 1);
                Some(Expr::op(ty.clone(), "Some($0)", vec![inner]))
            }
            1 => Some(Expr::atom(ty.clone(), format!("Option::<{}>::None", item.name()))),
            2 => {
                item.int()?;
                let a = self.expr(item, depth - 1);
                if self.chance(200) {
                    let shift = self.expr(&Ty::Int(Int::U32), depth - 1);
                    return Some(Expr::op(ty.clone(), "$0.checked_shl($1)", vec![a, shift]));
                }
                let b = self.expr(item, depth - 1);
                let op = self
                    .prng
                    .pick(&["checked_add", "checked_sub", "checked_mul", "checked_div", "checked_rem"]);
                Some(Expr::op(ty.clone(), format!("$0.{op}($1)"), vec![a, b]))
            }
            3 => {
                let int = item.int()?;
                let iterator = self.iterator(int, depth)?;
                let op = self.prng.pick(&["max", "min", "last"]);
                Some(Expr::op(ty.clone(), format!("$0.{op}()"), vec![iterator]))
            }
            _ => {
                let inner = self.expr(ty, depth - 1);
                let condition = self.expr(&Ty::Bool, depth - 1);
                Some(Expr::op(
                    ty.clone(),
                    format!("(if $1 {{ $0 }} else {{ Option::<{}>::None }})", item.name()),
                    vec![inner, condition],
                ))
            }
        }
    }

    fn vec_expr(&mut self, ty: &Ty, item: &Ty, depth: u32) -> Option<Expr> {
        match self.prng.weighted(&[4, 3, 3, 2, 2]) {
            0 => {
                let count = self.between(0, 4);
                let parts: Vec<Expr> = (0..count).map(|_| self.expr(item, depth - 1)).collect();
                if parts.is_empty() {
                    return Some(Expr::atom(ty.clone(), format!("Vec::<{}>::new()", item.name())));
                }
                Some(list_expr(ty, "vec![", "]", parts))
            }
            1 => {
                let int = item.int()?;
                let iterator = self.iterator(int, depth)?;
                Some(Expr::op(
                    ty.clone(),
                    format!("vcap($0.collect::<Vec<{}>>())", item.name()),
                    vec![iterator],
                ))
            }
            2 => {
                let length = self.length(1, ARRAY_LENGTH_MAX);
                let array = Ty::Array(Box::new(item.clone()), length);
                let inner = self.expr(&array, depth - 1);
                Some(Expr::op(ty.clone(), "$0.to_vec()", vec![inner]))
            }
            3 => {
                let inner = self.expr(ty, depth - 1);
                let op = if self.is_copy(item) { "copied" } else { "cloned" };
                Some(Expr::op(
                    ty.clone(),
                    format!("$0.iter().rev().{op}().collect::<Vec<_>>()"),
                    vec![inner],
                ))
            }
            _ => {
                let a = self.expr(ty, depth - 1);
                let b = self.expr(ty, depth - 1);
                Some(Expr::op(
                    ty.clone(),
                    "vcap($0.into_iter().chain($1).collect::<Vec<_>>())",
                    vec![a, b],
                ))
            }
        }
    }

    fn string_expr(&mut self, depth: u32) -> Option<Expr> {
        match self.prng.weighted(&[5, 4, 3, 2, 2, 2]) {
            0 => {
                let first = self.ty(1);
                let second = self.ty(1);
                let a = self.expr(&first, depth - 1);
                let b = self.expr(&second, depth - 1);
                let style = self.prng.pick(&["{:?}-{:?}", "{:?}{:?}", "<{:?}|{:?}>", "{:#?}{:?}"]);
                Some(Expr::op(Ty::String, format!("cap(format!(\"{style}\", $0, $1))"), vec![a, b]))
            }
            1 => {
                let int = self.int();
                let from = self.prng.pick(&[Ty::Int(int), Ty::F64, Ty::F32, Ty::Char, Ty::Bool]).clone();
                let a = self.expr(&from, depth - 1);
                let style = match from {
                    Ty::Int(_) => self
                        .prng
                        .pick(&["{}", "{:x}", "{:08}", "{:+}", "{:e}", "{:>6}", "{:b}", "{:o}", "{:#X}"]),
                    Ty::F32 | Ty::F64 => self.prng.pick(&["{}", "{:e}", "{:.3}", "{:+}", "{:10.2}", "{:?}"]),
                    _ => self.prng.pick(&["{}", "{:?}", "{:>4}"]),
                };
                Some(Expr::op(Ty::String, format!("format!(\"{style}\", $0)"), vec![a]))
            }
            2 => {
                let a = self.expr(&Ty::String, depth - 1);
                let op = self.prng.pick(&[
                    "$0.to_uppercase()",
                    "$0.chars().rev().collect::<String>()",
                    "$0.replace('a', \"bb\")",
                    "$0.trim().to_string()",
                    "$0.split('-').map(|p| p.len().to_string()).collect::<Vec<_>>().join(\",\")",
                    "$0.chars().filter(|c| c.is_alphanumeric()).collect::<String>()",
                    "$0.to_lowercase()",
                ]);
                Some(Expr::op(Ty::String, format!("cap({op})"), vec![a]))
            }
            3 => {
                let a = self.expr(&Ty::String, depth - 1);
                let b = self.expr(&Ty::String, depth - 1);
                Some(Expr::op(Ty::String, "cap($0 + &$1)", vec![a, b]))
            }
            4 => {
                let a = self.expr(&Ty::String, depth - 1);
                let b = self.expr(&Ty::usize(), depth - 1);
                Some(Expr::op(Ty::String, "$0.chars().skip($1 % 5).collect::<String>()", vec![a, b]))
            }
            _ => {
                let a = self.expr(&Ty::Char, depth - 1);
                Some(Expr::op(Ty::String, "$0.to_string().repeat(3)", vec![a]))
            }
        }
    }
}

pub fn int_text(int: Int, value: i128) -> String {
    if value >= 0 {
        return format!("{value}{}", int.name());
    }
    let bits = int.bits();
    if value == i128::MIN || bits < 128 && value == -(1i128 << (bits - 1)) {
        return format!("{}::MIN", int.name());
    }
    format!("(-{}{})", value.unsigned_abs(), int.name())
}

pub fn tuple_expr(ty: &Ty, parts: Vec<Expr>) -> Expr {
    let slots: Vec<String> = (0..parts.len()).map(|slot| format!("${slot}")).collect();
    Expr::op(ty.clone(), format!("({},)", slots.join(", ")), parts)
}

pub fn list_expr(ty: &Ty, open: &str, close: &str, parts: Vec<Expr>) -> Expr {
    let slots: Vec<String> = (0..parts.len()).map(|slot| format!("${slot}")).collect();
    Expr::op(ty.clone(), format!("{open}{}{close}", slots.join(", ")), parts)
}

pub fn struct_expr(ty: &Ty, index: usize, parts: Vec<Expr>) -> Expr {
    let slots: Vec<String> = (0..parts.len()).map(|slot| format!("f{slot}: ${slot}")).collect();
    Expr::op(ty.clone(), format!("(S{index} {{ {} }})", slots.join(", ")), parts)
}

pub fn variant_expr(ty: &Ty, index: usize, choice: usize, variant: &Variant, parts: Vec<Expr>) -> Expr {
    if parts.is_empty() {
        return Expr::atom(ty.clone(), format!("E{index}::V{choice}"));
    }
    if variant.named {
        let slots: Vec<String> = (0..parts.len()).map(|slot| format!("f{slot}: ${slot}")).collect();
        Expr::op(ty.clone(), format!("(E{index}::V{choice} {{ {} }})", slots.join(", ")), parts)
    } else {
        let slots: Vec<String> = (0..parts.len()).map(|slot| format!("${slot}")).collect();
        Expr::op(ty.clone(), format!("E{index}::V{choice}({})", slots.join(", ")), parts)
    }
}
