use super::ast::{Expr, Function, Int, Item, Part, Program, Stmt, Ty};
use super::expr::{Access, CONTAINER_LENGTH_MAX, Gen, Param, Sig, Var, Variant};
use super::neon::NEON_STMT_PER_MILLE;
use super::prelude::PRELUDE;

pub const STRUCTS_MAX: u64 = 4;
pub const ENUMS_MAX: u64 = 3;
pub const TRAITS_MAX: u64 = 2;
pub const FUNCTIONS_MAX: u64 = 7;
pub const FIELDS_MAX: u64 = 4;
pub const PARAMS_MAX: u64 = 4;
pub const BLOCK_DEPTH_MAX: u32 = 3;
pub const STMT_EXPR_DEPTH_MAX: u64 = 3;
pub const LOOP_ITERATIONS_MAX: u64 = 16;
pub const RECURSION_DEPTH_MAX: u64 = 6;
pub const MAIN_COST_MAX: u64 = 60_000;

pub fn generate(seed: u64) -> Program {
    let mut generator = Gen::new(seed);
    generator.program()
}

impl Gen {
    fn program(&mut self) -> Program {
        let mut items: Vec<Item> = PRELUDE
            .split("\n\n")
            .filter(|chunk| !chunk.trim().is_empty())
            .map(|chunk| Item::Text(format!("{chunk}\n")))
            .collect();
        if self.corpus {
            items.push(Item::Text(super::corpus::CORPUS_ITEMS.to_string()));
        }
        if self.simd {
            items.push(Item::Text(super::simd::SIMD_ITEMS.to_string()));
            items.push(Item::Text(self.neon_items()));
        }
        if self.tail {
            if let Some(Item::Text(header)) = items.first_mut() {
                header.insert_str(0, super::tail::TAIL_FEATURES);
            }
            items.push(Item::Text(super::tail::TAIL_ITEMS.to_string()));
        }
        let structs = self.between(0, STRUCTS_MAX);
        let enums = self.between(0, ENUMS_MAX);
        for _ in 0..structs.max(enums) {
            if (self.structs.len() as u64) < structs {
                items.push(Item::Text(self.struct_def()));
            }
            if (self.enums.len() as u64) < enums {
                items.push(Item::Text(self.enum_def()));
            }
        }
        let traits = self.between(0, TRAITS_MAX);
        for _ in 0..traits {
            items.extend(self.trait_def());
        }
        let functions = self.between(1, FUNCTIONS_MAX * self.scale);
        for _ in 0..functions {
            if !self.structs.is_empty() && self.chance(250) {
                let owner = self.prng.index(self.structs.len());
                let method = self.function(Some(owner));
                items.push(Item::Impl {
                    head: format!("impl S{owner}"),
                    functions: vec![method],
                });
            } else {
                let function = self.function(None);
                items.push(Item::Function(function));
            }
        }
        items.push(Item::Function(self.main()));
        Program {
            overflow_checks: self.overflow_checks,
            codegen_units: self.codegen_units,
            debuginfo: self.debuginfo,
            items,
        }
    }

    fn struct_def(&mut self) -> String {
        let index = self.structs.len();
        let count = if self.chance(200) {
            self.between(6, 10)
        } else {
            self.between(1, FIELDS_MAX)
        };
        let fields: Vec<Ty> = (0..count).map(|_| self.ty(2)).collect();
        self.structs.push(fields.clone());
        let scalar = fields
            .iter()
            .all(|field| matches!(field, Ty::Int(_) | Ty::F32 | Ty::F64 | Ty::Bool | Ty::Char));
        let packed = scalar && self.chance(250);
        if packed {
            self.packed.insert(index);
        }
        let repr = if packed {
            self.prng
                .pick(&[
                    "#[repr(C, packed)]
",
                    "#[repr(packed(2))]
",
                    "#[repr(packed)]
",
                ])
                .to_string()
        } else {
            self.prng
                .pick(&[
                    "",
                    "",
                    "",
                    "#[repr(C)]
",
                    "#[repr(align(16))]
",
                    "#[repr(C, align(32))]
",
                ])
                .to_string()
        };
        let copy = if self.is_copy(&Ty::Struct(index)) { "Clone, Copy" } else { "Clone" };
        let declared: Vec<String> = fields
            .iter()
            .enumerate()
            .map(|(field, ty)| format!("    pub f{field}: {},\n", ty.name()))
            .collect();
        let hashed: Vec<String> = (0..fields.len())
            .map(|field| {
                if packed {
                    format!("        a = mix(a, {{ self.f{field} }}.hsh());\n")
                } else {
                    format!("        a = mix(a, self.f{field}.hsh());\n")
                }
            })
            .collect();
        let drop = if copy == "Clone" && self.chance(400) {
            format!("\nimpl Drop for S{index} {{\n    fn drop(&mut self) {{\n        drop_note(self.hsh() ^ {index});\n    }}\n}}\n")
        } else {
            String::new()
        };
        format!(
            "{repr}#[derive({copy}, Debug, PartialEq)]\npub struct S{index} {{\n{}}}\n\nimpl Hsh for S{index} {{\n    fn hsh(&self) -> u64 {{\n        let mut a: u64 = {};\n{}        a\n    }}\n}}\n{drop}",
            declared.concat(),
            0x51 + index,
            hashed.concat()
        )
    }

    fn enum_def(&mut self) -> String {
        let index = self.enums.len();
        let fieldless = self.chance(200);
        let count = if fieldless { self.between(2, 6) } else { self.between(1, 4) };
        let mut variants = Vec::new();
        for _ in 0..count {
            let fields_count = if fieldless || self.chance(300) { 0 } else { self.between(1, 3) };
            let fields: Vec<Ty> = (0..fields_count).map(|_| self.ty(2)).collect();
            let named = !fields.is_empty() && self.chance(300);
            variants.push(Variant { fields, named });
        }
        self.enums.push(variants.clone());
        let copy = if self.is_copy(&Ty::Enum(index)) { "Clone, Copy" } else { "Clone" };
        let mut declared = String::new();
        let mut arms = String::new();
        let repr = if fieldless && self.chance(600) {
            Some(
                *self
                    .prng
                    .pick(&[Int::U8, Int::I8, Int::I16, Int::U32, Int::I32, Int::I64, Int::U64]),
            )
        } else {
            None
        };
        let mut discriminant: i128 = repr.map_or(0, |int| {
            if int.signed() {
                -(self.prng.below(50) as i128)
            } else {
                self.prng.below(50) as i128
            }
        });
        for (choice, variant) in variants.iter().enumerate() {
            if variant.fields.is_empty() && repr.is_some() {
                declared.push_str(&format!("    V{choice} = {discriminant},\n"));
                discriminant += 1 + self.prng.below(20) as i128;
                arms.push_str(&format!("            E{index}::V{choice} => {},\n", 0x1000 + choice));
                continue;
            }
            if variant.fields.is_empty() {
                declared.push_str(&format!("    V{choice},\n"));
                arms.push_str(&format!("            E{index}::V{choice} => {},\n", 0x1000 + choice));
                continue;
            }
            let names: Vec<String> = (0..variant.fields.len()).map(|field| format!("x{field}")).collect();
            let hashes: Vec<String> = names.iter().map(|name| format!("a = mix(a, {name}.hsh());")).collect();
            if variant.named {
                let fields: Vec<String> = variant
                    .fields
                    .iter()
                    .enumerate()
                    .map(|(field, ty)| format!("f{field}: {}", ty.name()))
                    .collect();
                declared.push_str(&format!("    V{choice} {{ {} }},\n", fields.join(", ")));
                let bindings: Vec<String> = names.iter().enumerate().map(|(field, name)| format!("f{field}: {name}")).collect();
                arms.push_str(&format!(
                    "            E{index}::V{choice} {{ {} }} => {{ let mut a: u64 = {}; {} a }}\n",
                    bindings.join(", "),
                    choice,
                    hashes.join(" ")
                ));
            } else {
                let fields: Vec<String> = variant.fields.iter().map(Ty::name).collect();
                declared.push_str(&format!("    V{choice}({}),\n", fields.join(", ")));
                arms.push_str(&format!(
                    "            E{index}::V{choice}({}) => {{ let mut a: u64 = {}; {} a }}\n",
                    names.join(", "),
                    choice,
                    hashes.join(" ")
                ));
            }
        }
        let repr = repr.map_or(String::new(), |int| format!("#[repr({})]\n", int.name()));
        format!(
            "{repr}#[derive({copy}, Debug, PartialEq)]\npub enum E{index} {{\n{declared}}}\n\nimpl Hsh for E{index} {{\n    fn hsh(&self) -> u64 {{\n        match self {{\n{arms}        }}\n    }}\n}}\n"
        )
    }

    fn trait_def(&mut self) -> Vec<Item> {
        let index = self.traits.len();
        let mut items = vec![Item::Text(format!(
            "pub trait T{index} {{\n    fn t{index}(&self, x: u64) -> u64;\n}}\n\npub fn gt{index}<T: T{index}>(t: &T, x: u64) -> u64 {{\n    t.t{index}(x) ^ t.t{index}(x >> 1).rotate_left(9)\n}}\n"
        ))];
        let mut implementors: Vec<Ty> = Vec::new();
        let count = self.between(1, 3);
        for _ in 0..count {
            let candidate = match self.prng.weighted(&[3, 3, 2]) {
                0 if !self.structs.is_empty() => Ty::Struct(self.prng.index(self.structs.len())),
                1 if !self.enums.is_empty() => Ty::Enum(self.prng.index(self.enums.len())),
                _ => Ty::Int(self.int()),
            };
            if implementors.contains(&candidate) {
                continue;
            }
            implementors.push(candidate.clone());
            self.scopes.push(vec![
                Var {
                    name: "self".to_string(),
                    ty: candidate.clone(),
                    access: Access::Ref,
                    mutable: false,
                },
                Var::value("x", Ty::u64(), false),
            ]);
            self.h_ok = false;
            self.budget = 0;
            let body = self.expr(&Ty::u64(), 3);
            self.scopes.pop();
            items.push(Item::Impl {
                head: format!("impl T{index} for {}", candidate.name()),
                functions: vec![Function {
                    signature: format!("fn t{index}(&self, x: u64) -> u64"),
                    body: Vec::new(),
                    tail: Some(body),
                }],
            });
        }
        self.traits.push(implementors);
        items
    }

    fn function(&mut self, method_of: Option<usize>) -> Function {
        let name = if method_of.is_some() { self.fresh("m") } else { self.fresh("f") };
        let depth_max = if method_of.is_none() && self.chance(250) {
            Some(self.between(1, RECURSION_DEPTH_MAX))
        } else {
            None
        };
        let mut params = Vec::new();
        let mut scope = Vec::new();
        let mut declared = Vec::new();
        if let Some(owner) = method_of {
            declared.push("&self".to_string());
            scope.push(Var {
                name: "self".to_string(),
                ty: Ty::Struct(owner),
                access: Access::Ref,
                mutable: false,
            });
        }
        if depth_max.is_some() {
            declared.push("d: u32".to_string());
            scope.push(Var::value("d", Ty::Int(Int::U32), false));
        }
        let count = if self.chance(150) {
            self.between(5, 9)
        } else {
            self.between(0, PARAMS_MAX)
        };
        let ref_mut_weight = if depth_max.is_none() && method_of.is_none() { 2 } else { 0 };
        for position in 0..count {
            let ty = self.ty(2);
            let pname = format!("p{position}");
            let kind = self.prng.weighted(&[7, 2, ref_mut_weight]);
            if kind == 2 && position + 1 == count {
                declared.push(format!("{pname}: &mut {}", ty.name()));
                scope.push(Var {
                    name: pname,
                    ty: ty.clone(),
                    access: Access::RefMut,
                    mutable: true,
                });
                params.push(Param::RefMut(ty));
            } else if kind >= 1 {
                declared.push(format!("{pname}: &{}", ty.name()));
                scope.push(Var {
                    name: pname,
                    ty: ty.clone(),
                    access: Access::Ref,
                    mutable: false,
                });
                params.push(Param::Ref(ty));
            } else {
                let mutable = self.chance(300);
                declared.push(format!("{}{pname}: {}", if mutable { "mut " } else { "" }, ty.name()));
                scope.push(Var::value(pname, ty.clone(), mutable));
                params.push(Param::Value(ty));
            }
        }
        declared.push("h: &mut u64".to_string());
        let ret = self.ty(2);
        let signature = format!("pub fn {name}({}) -> {}", declared.join(", "), ret.name());
        let levels = depth_max.map_or(1, |depth| depth + 1);
        let total = 1u64 << self.between(4, 12);
        let budget = (total / levels).max(4);
        let mut sig = Sig {
            name: name.clone(),
            depth_max,
            params,
            ret: ret.clone(),
            cost: u64::MAX,
            method_of,
        };
        self.scopes.clear();
        self.scopes.push(scope);
        self.h_ok = true;
        self.budget = budget;
        self.frozen.clear();
        self.hidden.clear();
        let statements = self.between(1, 8 * self.scale);
        let recurse_at = depth_max.map(|_| self.prng.below(statements));
        let mut body = Vec::new();
        self.scopes.push(Vec::new());
        for position in 0..statements {
            if recurse_at == Some(position) {
                self.recursion(&sig, &mut body);
            }
            if self.budget < 4 {
                break;
            }
            self.budget -= 1;
            self.stmt(0, &mut body);
        }
        let tail = self.expr(&ret, 3);
        self.scopes.clear();
        let used = budget - self.budget + 1;
        sig.cost = used * levels + 1;
        self.sigs.push(sig);
        Function {
            signature,
            body,
            tail: Some(tail),
        }
    }

    fn recursion(&mut self, sig: &Sig, body: &mut Vec<Stmt>) {
        let mut call_sig = sig.clone();
        call_sig.depth_max = None;
        let Some((text, mut arguments)) = self.call_arguments(&call_sig, 2, 1) else {
            return;
        };
        let fallback = self.expr(&sig.ret, 1);
        arguments.insert(0, fallback);
        let name = self.fresh("r");
        let init = Expr::op(
            sig.ret.clone(),
            format!("(if d > 0 {{ {}(d - 1, {text}) }} else {{ $0 }})", sig.name),
            arguments,
        );
        body.push(Stmt::Let {
            name: name.clone(),
            mutable: false,
            ty: sig.ret.clone(),
            init,
        });
        self.declare(Var::value(name, sig.ret.clone(), false));
    }

    fn main(&mut self) -> Function {
        self.scopes.clear();
        self.frozen.clear();
        self.hidden.clear();
        self.h_ok = true;
        self.budget = MAIN_COST_MAX * self.scale;
        self.scopes.push(Vec::new());
        let mut body = vec![
            Stmt::line(format!("let mut hv: u64 = {};", self.prng.next_u64()), Vec::new()),
            Stmt::line("let h = &mut hv;", Vec::new()),
        ];
        if self.tail {
            self.tail_probe(&mut body);
        }
        let statements = self.between(4, 24 * self.scale);
        for _ in 0..statements {
            if self.budget < 4 {
                break;
            }
            self.budget -= 1;
            if self.simd && self.neon.chance(NEON_STMT_PER_MILLE) {
                body.push(self.neon_stmt());
            }
            self.stmt(0, &mut body);
        }
        if self.simd {
            body.push(self.neon_stmt());
        }
        body.push(Stmt::line("println!(\"{} {}\", *h, DROPS.load(Ordering::SeqCst));", Vec::new()));
        if self.chance(100) {
            body.push(Stmt::line("std::process::exit((*h % 3) as i32);", Vec::new()));
        }
        self.scopes.clear();
        Function {
            signature: "fn main()".to_string(),
            body,
            tail: None,
        }
    }

    fn stmt_depth(&mut self) -> u32 {
        u32::try_from(self.between(1, STMT_EXPR_DEPTH_MAX)).expect("small")
    }

    fn declare(&mut self, var: Var) {
        self.scopes.last_mut().expect("a scope").push(var);
    }

    pub fn block(&mut self, depth: u32, extra: Vec<Var>) -> Vec<Stmt> {
        self.scopes.push(extra);
        let mut out = Vec::new();
        let count = self.between(1, 4);
        for _ in 0..count {
            if self.budget < 4 {
                break;
            }
            self.budget -= 1;
            self.stmt(depth + 1, &mut out);
        }
        self.scopes.pop();
        out
    }

    fn looped(&mut self, iterations: u64, depth: u32, extra: Vec<Var>) -> Option<Vec<Stmt>> {
        let per = self.budget / iterations.max(1);
        if per < 8 {
            return None;
        }
        let saved = self.budget;
        self.budget = per - 1;
        let body = self.block(depth, extra);
        let used = per - self.budget;
        self.budget = saved - used * iterations;
        Some(body)
    }

    fn writable_types(&self) -> Vec<Ty> {
        let mut types = Vec::new();
        for var in self.visible() {
            if !self.writable(&var) || !self.is_value(&var.ty) {
                continue;
            }
            self.collect_types(&var.ty, 3, &mut types);
        }
        types.sort();
        types.dedup();
        types
    }

    fn collect_types(&self, ty: &Ty, depth: u32, out: &mut Vec<Ty>) {
        out.push(ty.clone());
        if depth == 0 {
            return;
        }
        match ty {
            Ty::Tuple(items) => items.iter().for_each(|item| self.collect_types(item, depth - 1, out)),
            Ty::Struct(index) => self.structs[*index]
                .iter()
                .for_each(|item| self.collect_types(item, depth - 1, out)),
            Ty::Array(item, _) | Ty::Boxed(item) => self.collect_types(item, depth - 1, out),
            _ => {}
        }
    }

    fn root_of(place: &Expr) -> String {
        let text = place.text();
        let trimmed = text.trim_start_matches(['(', '*']);
        trimmed.chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_').collect()
    }

    pub fn stmt(&mut self, depth: u32, out: &mut Vec<Stmt>) {
        let nest = if depth < BLOCK_DEPTH_MAX { 1 } else { 0 };
        let panics = if self.panics { 1 } else { 0 };
        let traits = if self.traits.is_empty() { 0 } else { 2 };
        let weights = [
            20,
            12,
            10,
            6,
            6 * nest,
            5 * nest,
            3 * nest,
            4 * nest,
            4 * nest,
            3 * nest,
            3 * nest,
            8,
            3,
            4,
            panics,
            3,
            traits,
            2 * nest,
            3,
            4,
            if self.corpus { 6 } else { 0 },
            if self.simd { 5 } else { 0 },
            if self.tail { 4 } else { 0 },
        ];
        for _ in 0..8 {
            let before = out.len();
            match self.prng.weighted(&weights) {
                0 => self.let_stmt(out),
                1 => {
                    let ty = self.ty(2);
                    let d = self.stmt_depth();
                    let value = self.expr(&ty, d);
                    out.push(Stmt::line("*h = mix(*h, ($0).hsh());", vec![value]));
                }
                2 => self.assign_stmt(out),
                3 => self.compound_stmt(out),
                4 => self.if_stmt(depth, out),
                5 => self.for_range(depth, out),
                6 => self.while_stmt(depth, out),
                7 => self.for_collection(depth, out),
                8 => self.match_enum_stmt(depth, out),
                9 => self.match_int_stmt(depth, out),
                10 => self.if_let_stmt(depth, out),
                11 => self.container_stmt(depth, out),
                12 => self.print_stmt(out),
                13 => self.ref_mut_call(out),
                14 => self.panic_stmt(out),
                15 => self.closure_let(out),
                16 => self.dyn_stmt(out),
                18 => self.abi_stmt(out),
                19 => self.library_stmt(out),
                20 => self.corpus_stmt(out),
                21 => self.simd_stmt(out),
                22 => self.tail_stmt(out),
                _ => self.loop_stmt(depth, out),
            }
            if out.len() > before {
                return;
            }
        }
    }

    fn let_stmt(&mut self, out: &mut Vec<Stmt>) {
        let ty = self.ty(2);
        let d = self.stmt_depth();
        let init = self.expr(&ty, d);
        let name = self.fresh("v");
        let mutable = self.chance(600);
        out.push(Stmt::Let {
            name: name.clone(),
            mutable,
            ty: ty.clone(),
            init,
        });
        self.declare(Var::value(name, ty, mutable));
    }

    fn assign_stmt(&mut self, out: &mut Vec<Stmt>) {
        let types = self.writable_types();
        if types.is_empty() {
            return;
        }
        let ty = types[self.prng.index(types.len())].clone();
        let Some(place) = self.place(&ty, true) else { return };
        let d = self.stmt_depth();
        let value = self.expr(&ty, d);
        out.push(Stmt::line("$0 = $1;", vec![place, value]));
    }

    fn compound_stmt(&mut self, out: &mut Vec<Stmt>) {
        let types: Vec<Ty> = self
            .writable_types()
            .into_iter()
            .filter(|ty| matches!(ty, Ty::Int(_) | Ty::F32 | Ty::F64))
            .collect();
        if types.is_empty() {
            return;
        }
        let ty = types[self.prng.index(types.len())].clone();
        let Some(place) = self.place(&ty, true) else { return };
        let d = self.stmt_depth();
        let value = self.expr(&ty, d);
        let template = match ty {
            Ty::Int(int) => {
                let mut choices: Vec<String> = [
                    "$0 ^= $1;",
                    "$0 |= $1;",
                    "$0 &= $1;",
                    "$0 = $0.wrapping_add($1);",
                    "$0 = $0.wrapping_mul($1);",
                ]
                .map(String::from)
                .to_vec();
                if !self.overflow_checks || self.panics {
                    choices.extend(["$0 += $1;", "$0 -= $1;", "$0 *= $1;"].map(String::from));
                }
                choices.push(format!("$0 <<= $1 & {};", int.bits() - 1));
                choices.push(format!("$0 >>= $1 & {};", int.bits() - 1));
                choices[self.prng.index(choices.len())].clone()
            }
            _ => self
                .prng
                .pick(&["$0 += $1;", "$0 -= $1;", "$0 *= $1;", "$0 /= $1;", "$0 %= $1;"])
                .to_string(),
        };
        out.push(Stmt::line(template, vec![place, value]));
    }

    fn if_stmt(&mut self, depth: u32, out: &mut Vec<Stmt>) {
        let condition = self.expr(&Ty::Bool, 2);
        let then = self.block(depth, Vec::new());
        let mut parts = vec![Part {
            head: "if $0".to_string(),
            arguments: vec![condition],
            body: then,
        }];
        if self.chance(600) {
            let otherwise = self.block(depth, Vec::new());
            parts.push(Part {
                head: "else".to_string(),
                arguments: Vec::new(),
                body: otherwise,
            });
        }
        out.push(Stmt::Block {
            parts,
            tail: String::new(),
        });
    }

    fn for_range(&mut self, depth: u32, out: &mut Vec<Stmt>) {
        let iterations = self.between(1, LOOP_ITERATIONS_MAX);
        let int = self.int();
        let low = self.prng.below(10);
        let high = low + iterations;
        let name = self.fresh("i");
        let range = match self.prng.weighted(&[5, 2, 2, 1]) {
            0 => format!("{low}{t}..{high}{t}", t = int.name()),
            1 => format!("({low}{t}..{high}{t}).rev()", t = int.name()),
            2 => format!("({low}{t}..={high}{t}).step_by({})", self.between(1, 3), t = int.name()),
            _ => format!("({low}{t}..{high}{t}).skip(1)", t = int.name()),
        };
        let Some(body) = self.looped(iterations + 1, depth, vec![Var::value(name.clone(), Ty::Int(int), false)]) else {
            return;
        };
        out.push(Stmt::Block {
            parts: vec![Part {
                head: format!("for {name} in {range}"),
                arguments: Vec::new(),
                body,
            }],
            tail: String::new(),
        });
    }

    fn while_stmt(&mut self, depth: u32, out: &mut Vec<Stmt>) {
        let iterations = self.between(1, LOOP_ITERATIONS_MAX);
        let name = self.fresh("w");
        let Some(mut body) = self.looped(iterations, depth, vec![Var::value(name.clone(), Ty::Int(Int::U32), false)]) else {
            return;
        };
        body.insert(0, Stmt::line(format!("{name} += 1;"), Vec::new()));
        out.push(Stmt::line(format!("let mut {name}: u32 = 0;"), Vec::new()));
        out.push(Stmt::Block {
            parts: vec![Part {
                head: format!("while {name} < {iterations}"),
                arguments: Vec::new(),
                body,
            }],
            tail: String::new(),
        });
    }

    fn loop_stmt(&mut self, depth: u32, out: &mut Vec<Stmt>) {
        let iterations = self.between(1, LOOP_ITERATIONS_MAX);
        let name = self.fresh("l");
        let Some(mut body) = self.looped(iterations + 1, depth, vec![Var::value(name.clone(), Ty::Int(Int::U64), false)]) else {
            return;
        };
        body.insert(0, Stmt::line(format!("if {name} >= {iterations} {{ break; }}"), Vec::new()));
        body.insert(1, Stmt::line(format!("{name} += 1;"), Vec::new()));
        out.push(Stmt::line(format!("let mut {name}: u64 = 0;"), Vec::new()));
        out.push(Stmt::Block {
            parts: vec![Part {
                head: "loop".to_string(),
                arguments: Vec::new(),
                body,
            }],
            tail: String::new(),
        });
    }

    fn for_collection(&mut self, depth: u32, out: &mut Vec<Stmt>) {
        let candidates: Vec<Var> = self
            .visible()
            .into_iter()
            .filter(|var| matches!(var.ty, Ty::Array(_, _) | Ty::Vec(_) | Ty::BTreeMap(_, _) | Ty::HashMap(_, _)))
            .collect();
        if candidates.is_empty() {
            return;
        }
        let var = candidates[self.prng.index(candidates.len())].clone();
        let root = var.root();
        let item = self.fresh("x");
        let mutate = self.writable(&var) && self.chance(300);
        let (head, extra, iterations) = match &var.ty {
            Ty::Array(element, _) | Ty::Vec(element) => {
                let length = if let Ty::Array(_, length) = &var.ty {
                    *length as u64
                } else {
                    CONTAINER_LENGTH_MAX
                };
                if mutate {
                    let extra = vec![Var {
                        name: item.clone(),
                        ty: (**element).clone(),
                        access: Access::RefMut,
                        mutable: true,
                    }];
                    (format!("for {item} in {root}.iter_mut()"), extra, length)
                } else if self.chance(300) {
                    let index = self.fresh("j");
                    let extra = vec![
                        Var::value(index.clone(), Ty::usize(), false),
                        Var {
                            name: item.clone(),
                            ty: (**element).clone(),
                            access: Access::Ref,
                            mutable: false,
                        },
                    ];
                    (format!("for ({index}, {item}) in {root}.iter().enumerate()"), extra, length)
                } else {
                    let extra = vec![Var {
                        name: item.clone(),
                        ty: (**element).clone(),
                        access: Access::Ref,
                        mutable: false,
                    }];
                    (format!("for {item} in {root}.iter()"), extra, length)
                }
            }
            Ty::BTreeMap(key, value) | Ty::HashMap(key, value) => {
                let key_name = self.fresh("k");
                let extra = vec![
                    Var {
                        name: key_name.clone(),
                        ty: Ty::Int(*key),
                        access: Access::Ref,
                        mutable: false,
                    },
                    Var {
                        name: item.clone(),
                        ty: (**value).clone(),
                        access: Access::Ref,
                        mutable: false,
                    },
                ];
                let source = if matches!(var.ty, Ty::HashMap(_, _)) {
                    format!("{{ let mut entries: Vec<_> = {root}.iter().collect(); entries.sort_by_key(|(k, _)| **k); entries }}")
                } else {
                    format!("{root}.iter()")
                };
                (format!("for ({key_name}, {item}) in {source}"), extra, CONTAINER_LENGTH_MAX)
            }
            _ => unreachable!("collection"),
        };
        let mutate = mutate && matches!(var.ty, Ty::Array(_, _) | Ty::Vec(_));
        if mutate {
            self.hidden.push(var.name.clone());
        } else {
            self.frozen.push(var.name.clone());
        }
        let body = self.looped(iterations, depth, extra);
        if mutate {
            self.hidden.pop();
        } else {
            self.frozen.pop();
        }
        let Some(body) = body else { return };
        out.push(Stmt::Block {
            parts: vec![Part {
                head,
                arguments: Vec::new(),
                body,
            }],
            tail: String::new(),
        });
    }

    fn match_enum_stmt(&mut self, depth: u32, out: &mut Vec<Stmt>) {
        if self.enums.is_empty() {
            return;
        }
        let index = self.prng.index(self.enums.len());
        let variants = self.enums[index].clone();
        let scrutinee = self.expr(&Ty::Enum(index), 2);
        let wildcard = variants.len() > 1 && self.chance(300);
        let count = if wildcard { variants.len() - 1 } else { variants.len() };
        let mut arms = Vec::new();
        let per = self.budget / (count as u64 + 1);
        let saved = self.budget;
        let mut spent = 0;
        for (choice, variant) in variants.iter().enumerate().take(count) {
            let mut scope = Vec::new();
            let pattern = self.variant_pattern(index, choice, variant, &mut scope);
            self.budget = per;
            let body = self.block(depth, scope);
            spent += per - self.budget;
            arms.push(Stmt::Block {
                parts: vec![Part {
                    head: format!("{pattern} =>"),
                    arguments: Vec::new(),
                    body,
                }],
                tail: String::new(),
            });
        }
        if wildcard {
            self.budget = per;
            let body = self.block(depth, Vec::new());
            spent += per - self.budget;
            arms.push(Stmt::Block {
                parts: vec![Part {
                    head: "_ =>".to_string(),
                    arguments: Vec::new(),
                    body,
                }],
                tail: String::new(),
            });
        }
        self.budget = saved.saturating_sub(spent);
        out.push(Stmt::Block {
            parts: vec![Part {
                head: "match $0".to_string(),
                arguments: vec![scrutinee],
                body: arms,
            }],
            tail: String::new(),
        });
    }

    fn match_int_stmt(&mut self, depth: u32, out: &mut Vec<Stmt>) {
        let int = self.int();
        let scrutinee = self.expr(&Ty::Int(int), 2);
        let low = 1 + self.prng.below(4);
        let high = low + self.prng.below(30);
        let mut heads = vec![("0 =>".to_string(), None), (format!("{low}..={high} =>"), None)];
        if int.signed() {
            heads.push((format!("{}::MIN..=-1 =>", int.name()), None));
        }
        if self.chance(400) {
            let guard = self.fresh("g");
            heads.push((format!("{guard} if {guard} % 2 == 1 =>"), Some(guard)));
        }
        heads.push(("_ =>".to_string(), None));
        let per = self.budget / heads.len() as u64;
        let saved = self.budget;
        let mut spent = 0;
        let mut arms = Vec::new();
        for (head, guard) in heads {
            self.budget = per;
            let extra = guard.map(|name| vec![Var::value(name, Ty::Int(int), false)]).unwrap_or_default();
            let body = self.block(depth, extra);
            spent += per - self.budget;
            arms.push(Stmt::Block {
                parts: vec![Part {
                    head,
                    arguments: Vec::new(),
                    body,
                }],
                tail: String::new(),
            });
        }
        self.budget = saved.saturating_sub(spent);
        out.push(Stmt::Block {
            parts: vec![Part {
                head: "match $0".to_string(),
                arguments: vec![scrutinee],
                body: arms,
            }],
            tail: String::new(),
        });
    }

    fn if_let_stmt(&mut self, depth: u32, out: &mut Vec<Stmt>) {
        if self.chance(400) {
            let candidates: Vec<Var> = self
                .visible()
                .into_iter()
                .filter(|var| matches!(var.ty, Ty::Vec(_)) && self.writable(var))
                .collect();
            if !candidates.is_empty() {
                let var = candidates[self.prng.index(candidates.len())].clone();
                let Ty::Vec(element) = &var.ty else { unreachable!("vec") };
                let name = self.fresh("x");
                self.frozen.push(var.name.clone());
                let body = self.looped(
                    CONTAINER_LENGTH_MAX,
                    depth,
                    vec![Var::value(name.clone(), (**element).clone(), false)],
                );
                self.frozen.pop();
                let Some(body) = body else { return };
                out.push(Stmt::Block {
                    parts: vec![Part {
                        head: format!("while let Some({name}) = {}.pop()", var.root()),
                        arguments: Vec::new(),
                        body,
                    }],
                    tail: String::new(),
                });
                return;
            }
        }
        let inner = self.ty(2);
        let option = Ty::Option(Box::new(inner.clone()));
        let scrutinee = self.expr(&option, 2);
        let name = self.fresh("x");
        let then = self.block(depth, vec![Var::value(name.clone(), inner, false)]);
        let mut parts = vec![Part {
            head: format!("if let Some({name}) = $0"),
            arguments: vec![scrutinee],
            body: then,
        }];
        if self.chance(500) {
            let otherwise = self.block(depth, Vec::new());
            parts.push(Part {
                head: "else".to_string(),
                arguments: Vec::new(),
                body: otherwise,
            });
        }
        out.push(Stmt::Block {
            parts,
            tail: String::new(),
        });
    }

    fn container_stmt(&mut self, depth: u32, out: &mut Vec<Stmt>) {
        let types: Vec<Ty> = self
            .writable_types()
            .into_iter()
            .filter(|ty| {
                matches!(
                    ty,
                    Ty::Vec(_) | Ty::String | Ty::BTreeMap(_, _) | Ty::HashMap(_, _) | Ty::Array(_, _)
                )
            })
            .collect();
        if types.is_empty() {
            return;
        }
        let ty = types[self.prng.index(types.len())].clone();
        let Some(place) = self.place(&ty, true) else { return };
        self.hidden.push(Gen::root_of(&place));
        self.container_change(place, &ty, depth, out);
        self.hidden.pop();
    }

    fn container_change(&mut self, place: Expr, ty: &Ty, depth: u32, out: &mut Vec<Stmt>) {
        let d = self.stmt_depth();
        let limit = CONTAINER_LENGTH_MAX;
        match ty {
            Ty::Vec(element) => self.vec_stmt(place, element, d, out),
            Ty::Array(element, length) => {
                let ord = self.is_ord(element);
                match self.prng.weighted(&[2, if ord { 2 } else { 0 }, 2, 2, 2]) {
                    0 => out.push(Stmt::line("$0.reverse();", vec![place])),
                    1 => out.push(Stmt::line("$0.sort_unstable();", vec![place])),
                    2 => {
                        let a = self.expr(&Ty::usize(), d);
                        let b = self.expr(&Ty::usize(), d);
                        out.push(Stmt::line(format!("$0.swap($1 % {length}, $2 % {length});"), vec![place, a, b]));
                    }
                    3 => {
                        let amount = self.expr(&Ty::usize(), d);
                        out.push(Stmt::line(format!("$0.rotate_right($1 % {length});"), vec![place, amount]));
                    }
                    _ => {
                        let value = self.expr(element, d);
                        out.push(Stmt::line("$0.fill($1);", vec![place, value]));
                    }
                }
            }
            Ty::String => match self.prng.weighted(&[4, 3, 2, 2, 2]) {
                0 => {
                    let value = self.expr(&Ty::Char, d);
                    out.push(Stmt::line(format!("if $0.len() < {limit} {{ $0.push($1); }}"), vec![place, value]));
                }
                1 => {
                    let value = self.expr(&Ty::String, d);
                    out.push(Stmt::line(
                        format!("if $0.len() < {limit} {{ $0.push_str(&$1); }}"),
                        vec![place, value],
                    ));
                }
                2 => out.push(Stmt::line("$0.pop();", vec![place])),
                3 => {
                    let value = self.expr(&Ty::Char, d);
                    out.push(Stmt::line(
                        format!("if $0.len() < {limit} {{ $0.insert(0, $1); }}"),
                        vec![place, value],
                    ));
                }
                _ => {
                    let name = self.fresh("c");
                    let condition = self.closure_body(&name, &Ty::Char, &Ty::Bool, 2);
                    out.push(Stmt::line(format!("$0.retain(|{name}| $1);"), vec![place, condition]));
                }
            },
            Ty::BTreeMap(key, value) | Ty::HashMap(key, value) => {
                let key_ty = Ty::Int(*key);
                match self.prng.weighted(&[5, 2, 2, 2, 1]) {
                    0 => {
                        let k = self.expr(&key_ty, d);
                        let v = self.expr(value, d);
                        out.push(Stmt::line(
                            format!("if $0.len() < {limit} {{ $0.insert($1, $2); }}"),
                            vec![place, k, v],
                        ));
                    }
                    1 => {
                        let k = self.expr(&key_ty, d);
                        out.push(Stmt::line("$0.remove(&$1);", vec![place, k]));
                    }
                    2 => {
                        let k = self.expr(&key_ty, d);
                        let name = self.fresh("e");
                        let scope = vec![Var {
                            name: name.clone(),
                            ty: (**value).clone(),
                            access: Access::RefMut,
                            mutable: true,
                        }];
                        let body = self.block(depth, scope);
                        out.push(Stmt::Block {
                            parts: vec![Part {
                                head: format!("if let Some({name}) = $0.get_mut(&$1)"),
                                arguments: vec![place, k],
                                body,
                            }],
                            tail: String::new(),
                        });
                    }
                    3 => {
                        let k = self.expr(&key_ty, d);
                        let v = self.expr(value, d);
                        let w = self.expr(value, d);
                        out.push(Stmt::line(
                            format!("if $0.len() < {limit} {{ *$0.entry($1).or_insert($2) = $3; }}"),
                            vec![place, k, v, w],
                        ));
                    }
                    _ => {
                        if matches!(ty, Ty::BTreeMap(_, _)) {
                            out.push(Stmt::line("$0.pop_first();", vec![place]));
                        } else {
                            let name = self.fresh("k");
                            let condition = self.closure_body(&name, &key_ty, &Ty::Bool, 2);
                            out.push(Stmt::line(format!("$0.retain(|&{name}, _| $1);"), vec![place, condition]));
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn vec_stmt(&mut self, place: Expr, element: &Ty, d: u32, out: &mut Vec<Stmt>) {
        let limit = CONTAINER_LENGTH_MAX;
        let ord = self.is_ord(element);
        let copy = self.is_copy(element);
        match self
            .prng
            .weighted(&[6, 2, 2, 2, if ord { 3 } else { 0 }, 2, 2, if copy { 2 } else { 0 }, 2, 2])
        {
            0 => {
                let value = self.expr(element, d);
                out.push(Stmt::line(format!("if $0.len() < {limit} {{ $0.push($1); }}"), vec![place, value]));
            }
            1 => out.push(Stmt::line("$0.pop();", vec![place])),
            2 => {
                let count = self.expr(&Ty::usize(), d);
                out.push(Stmt::line("$0.truncate($1 % 8);", vec![place, count]));
            }
            3 => out.push(Stmt::line("$0.reverse();", vec![place])),
            4 => {
                let op = self
                    .prng
                    .pick(&["$0.sort();", "$0.sort_unstable();", "$0.sort_by(|a, b| b.cmp(a));", "$0.dedup();"]);
                out.push(Stmt::line(*op, vec![place]));
            }
            5 => {
                let value = self.expr(element, d);
                out.push(Stmt::line(
                    format!("if $0.len() < {limit} {{ $0.insert(0, $1); }}"),
                    vec![place, value],
                ));
            }
            6 => {
                let a = self.expr(&Ty::usize(), d);
                let b = self.expr(&Ty::usize(), d);
                out.push(Stmt::line(
                    "if !$0.is_empty() { let n = $0.len(); $0.swap($1 % n, $2 % n); }",
                    vec![place, a, b],
                ));
            }
            7 => {
                let name = self.fresh("x");
                let condition = self.closure_body(&name, element, &Ty::Bool, 2);
                out.push(Stmt::line(format!("$0.retain(|&{name}| $1);"), vec![place, condition]));
            }
            8 => {
                let length = self.length(1, 4);
                let array = Ty::Array(Box::new(element.clone()), length);
                let value = self.expr(&array, d);
                let op = if copy { "extend_from_slice(&$1)" } else { "extend($1)" };
                out.push(Stmt::line(format!("if $0.len() < {limit} {{ $0.{op}; }}"), vec![place, value]));
            }
            _ => {
                let amount = self.expr(&Ty::usize(), d);
                out.push(Stmt::line(
                    "if !$0.is_empty() { let n = $0.len(); $0.rotate_left($1 % n); }",
                    vec![place, amount],
                ));
            }
        }
    }

    fn print_stmt(&mut self, out: &mut Vec<Stmt>) {
        if self.chance(400) {
            out.push(Stmt::line("println!(\"{}\", *h);", Vec::new()));
            return;
        }
        let ty = self.ty(2);
        let d = self.stmt_depth();
        let value = self.expr(&ty, d);
        let style = self.prng.pick(&["{:?}", "{:#?}", "v={:?};"]);
        out.push(Stmt::line(format!("println!(\"{style}\", $0);"), vec![value]));
    }

    fn ref_mut_call(&mut self, out: &mut Vec<Stmt>) {
        let candidates: Vec<Sig> = self
            .sigs
            .iter()
            .filter(|sig| sig.method_of.is_none() && sig.cost <= self.budget)
            .filter(|sig| matches!(sig.params.last(), Some(Param::RefMut(_))))
            .cloned()
            .collect();
        if candidates.is_empty() {
            return;
        }
        let sig = candidates[self.prng.index(candidates.len())].clone();
        let Some(Param::RefMut(target_ty)) = sig.params.last().cloned() else {
            unreachable!("ref mut param")
        };
        let place = match self.place(&target_ty, true) {
            Some(place) => place,
            None => {
                let d = self.stmt_depth();
                let value = self.expr(&target_ty, d);
                Expr::op(target_ty.clone(), "{ $0 }", vec![value])
            }
        };
        self.hidden.push(Gen::root_of(&place));
        let mut value_sig = sig.clone();
        value_sig.params.pop();
        let arguments = self.call_arguments(&value_sig, 2, 1);
        self.hidden.pop();
        let Some((text, mut arguments)) = arguments else { return };
        if !self.consume(sig.cost) {
            return;
        }
        let text = text.strip_suffix('h').expect("h is last").to_string();
        arguments.insert(0, place);
        let name = self.fresh("v");
        let init = Expr::op(sig.ret.clone(), format!("{}({text}&mut $0, h)", sig.name), arguments);
        out.push(Stmt::Let {
            name: name.clone(),
            mutable: false,
            ty: sig.ret.clone(),
            init,
        });
        self.declare(Var::value(name, sig.ret, false));
    }

    fn panic_stmt(&mut self, out: &mut Vec<Stmt>) {
        let condition = self.expr(&Ty::Bool, 2);
        let int = self.int();
        let value = self.expr(&Ty::Int(int), 2);
        let template = match self.prng.weighted(&[4, 2, 2, 2, 1]) {
            0 => "if $0 { panic!(\"boom {}\", $1); }".to_string(),
            1 => "assert!(!$0, \"assert {:?}\", $1);".to_string(),
            2 => format!(
                "let _ = (if $0 {{ None }} else {{ Some($1) }}).expect(\"expect {}\");",
                self.prng.below(100)
            ),
            3 => "if $0 { std::process::exit(($1 & 63) as i32); }".to_string(),
            _ => "assert_eq!($0, false, \"{}\", $1);".to_string(),
        };
        out.push(Stmt::line(template, vec![condition, value]));
    }

    fn closure_let(&mut self, out: &mut Vec<Stmt>) {
        let argument = self.ty(1);
        let result = self.ty(1);
        let param = self.fresh("a");
        let body = self.closure_body(&param, &argument, &result, 3);
        let name = self.fresh("c");
        let ty = Ty::Closure(Box::new(argument.clone()), Box::new(result.clone()));
        let init = Expr::op(
            ty.clone(),
            format!("move |{param}: {}| -> {} {{ $0 }}", argument.name(), result.name()),
            vec![body],
        );
        out.push(Stmt::Let {
            name: name.clone(),
            mutable: false,
            ty: ty.clone(),
            init,
        });
        self.declare(Var::value(name, ty, false));
    }

    pub fn trait_expr(&mut self, depth: u32) -> Option<Expr> {
        if self.traits.is_empty() {
            return None;
        }
        let index = self.prng.index(self.traits.len());
        let implementors = self.traits[index].clone();
        if implementors.is_empty() {
            return None;
        }
        let dyns: Vec<Var> = self.visible().into_iter().filter(|var| var.ty == Ty::Dyn(index)).collect();
        let x = self.expr(&Ty::u64(), depth - 1);
        if !dyns.is_empty() && self.chance(500) {
            let var = dyns[self.prng.index(dyns.len())].clone();
            return Some(Expr::op(Ty::u64(), format!("{}.t{index}($0)", var.name), vec![x]));
        }
        let implementor = implementors[self.prng.index(implementors.len())].clone();
        let value = self.expr(&implementor, depth - 1);
        if self.chance(500) {
            Some(Expr::op(Ty::u64(), format!("gt{index}(&$0, $1)"), vec![value, x]))
        } else {
            Some(Expr::op(
                Ty::u64(),
                format!("(Box::new($0) as Box<dyn T{index}>).t{index}($1)"),
                vec![value, x],
            ))
        }
    }

    fn dyn_stmt(&mut self, out: &mut Vec<Stmt>) {
        let index = self.prng.index(self.traits.len());
        let implementors = self.traits[index].clone();
        if implementors.is_empty() {
            return;
        }
        let d = self.stmt_depth();
        if self.chance(500) {
            let implementor = implementors[self.prng.index(implementors.len())].clone();
            let value = self.expr(&implementor, d);
            let name = self.fresh("d");
            out.push(Stmt::Let {
                name: name.clone(),
                mutable: false,
                ty: Ty::Dyn(index),
                init: Expr::op(Ty::Dyn(index), "Box::new($0)", vec![value]),
            });
            self.declare(Var::value(name, Ty::Dyn(index), false));
            return;
        }
        let count = self.between(1, 3);
        let mut arguments = Vec::new();
        let mut parts = Vec::new();
        for slot in 0..count {
            let implementor = implementors[self.prng.index(implementors.len())].clone();
            arguments.push(self.expr(&implementor, d));
            parts.push(format!("Box::new(${slot}) as Box<dyn T{index}>"));
        }
        let x = self.expr(&Ty::u64(), d);
        let slot = arguments.len();
        arguments.push(x);
        let name = self.fresh("d");
        out.push(Stmt::line(
            format!(
                "for {name} in [{}].iter() {{ *h = mix(*h, {name}.t{index}(${slot})); }}",
                parts.join(", ")
            ),
            arguments,
        ));
    }
}
