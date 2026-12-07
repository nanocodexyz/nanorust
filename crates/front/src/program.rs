use crate::check::{Cx, Typeck};
use crate::collect::{Items, SourceFile, collect, lower_signatures};
use crate::lower::{Ctx, FnAbi, Lower, cold_fn_symbol, fn_abi};
use crate::world::{DefKind, World};
use crate::{Error, R};
use nanorust_ir::{Linkage, Module, Signature, Visibility};
use std::collections::{BTreeMap, HashMap};

pub struct Outcome {
    pub def: u32,
    pub result: Result<(), Error>,
}

pub struct Program {
    pub world: World,
    pub items: Items,
    pub module: Module,
    pub outcomes: Vec<Outcome>,
    pub check_ns: u64,
    pub lower_ns: u64,
}

pub struct ColdConfig {
    pub crate_name: String,
    pub cfg: Option<Vec<(String, Option<String>)>>,
    pub overflow_checks: bool,
    pub panic_symbols: HashMap<String, (String, Signature)>,
}

impl Default for ColdConfig {
    fn default() -> Self {
        ColdConfig {
            crate_name: String::new(),
            cfg: None,
            overflow_checks: true,
            panic_symbols: HashMap::new(),
        }
    }
}

pub struct ColdProgram {
    pub world: World,
    pub items: Items,
    pub module: Module,
    pub bodies: usize,
    pub checked: usize,
    pub lowered: usize,
    pub monomorphized: usize,
    pub unresolved_extern_calls: usize,
    pub signature_errors: usize,
    pub refused: Vec<(String, Error)>,
}

pub fn expand_file(
    path: &str,
    text: &str,
    edition: nanorust_syntax::Edition,
    overflow_checks: bool,
    cfg: Option<&[(String, Option<String>)]>,
) -> SourceFile {
    let (mut source, mut file) = crate::macros::expand(text, path, edition, overflow_checks, cfg);
    let extra = synthesize_derives(&source, &file);
    if !extra.is_empty() {
        source.push('\n');
        source.push_str(&extra);
        let mut reparsed = nanorust_syntax::File::default();
        if reparsed.parse(&source, edition).is_none() {
            file = reparsed;
        }
    }
    SourceFile {
        path: path.to_string(),
        source,
        file,
    }
}

fn synthesize_derives(source: &str, file: &nanorust_syntax::File) -> String {
    use nanorust_syntax::{N, T};
    let src = crate::syn::Src {
        source,
        tokens: &file.tokens,
        ast: &file.ast,
    };
    let mut out = String::new();
    let root = src.ast.root();
    for child in src.children(root) {
        if src.kind(child) != N::ItemStruct {
            continue;
        }
        let mut wants_default = false;
        let mut wants_clone = false;
        let mut wants_eq = false;
        let mut has_generics = false;
        let mut named_fields: Vec<String> = Vec::new();
        let mut tuple_fields = 0usize;
        for part in src.children(child) {
            match src.kind(part) {
                N::Attr => {
                    let s = &source[src.tokens.start[src.lo(part) as usize] as usize..src.tokens.end[src.hi(part) as usize - 1] as usize];
                    if s.contains("derive") {
                        if s.contains("Default") {
                            wants_default = true;
                        }
                        if s.contains("Clone") {
                            wants_clone = true;
                        }
                        if s.contains("PartialEq") {
                            wants_eq = true;
                        }
                    }
                }
                N::Generics => has_generics = true,
                N::NamedField => {
                    let mut tok = src.lo(part);
                    let hi = src.hi(part);
                    while tok < hi {
                        if src.tok(tok) == T::Colon && tok > src.lo(part) {
                            named_fields.push(src.text(tok - 1).to_string());
                            break;
                        }
                        tok += 1;
                    }
                }
                N::TupleField => tuple_fields += 1,
                _ => {}
            }
        }
        if has_generics || (!wants_default && !wants_clone && !wants_eq) {
            continue;
        }
        let mut struct_name = None;
        let mut tok = src.lo(child);
        let hi = src.hi(child);
        while tok + 1 < hi {
            if src.tok(tok) == T::KwStruct && src.tok(tok + 1) == T::Ident {
                struct_name = Some(src.text(tok + 1).to_string());
                break;
            }
            tok += 1;
        }
        let Some(name) = struct_name else { continue };
        let is_unit = named_fields.is_empty() && tuple_fields == 0;
        if wants_default {
            if is_unit {
                out.push_str(&format!(
                    "impl core::default::Default for {name} {{ fn default() -> Self {{ Self }} }}\n"
                ));
            } else if !named_fields.is_empty() {
                let inits: Vec<String> = named_fields
                    .iter()
                    .map(|f| format!("{f}: core::default::Default::default()"))
                    .collect();
                out.push_str(&format!(
                    "impl core::default::Default for {name} {{ fn default() -> Self {{ Self {{ {} }} }} }}\n",
                    inits.join(", ")
                ));
            } else {
                let inits = vec!["core::default::Default::default()"; tuple_fields].join(", ");
                out.push_str(&format!(
                    "impl core::default::Default for {name} {{ fn default() -> Self {{ Self({inits}) }} }}\n"
                ));
            }
        }
        if wants_clone {
            if is_unit {
                out.push_str(&format!(
                    "impl core::clone::Clone for {name} {{ fn clone(&self) -> Self {{ Self }} }}\n"
                ));
            } else if !named_fields.is_empty() {
                let inits: Vec<String> = named_fields
                    .iter()
                    .map(|f| format!("{f}: core::clone::Clone::clone(&self.{f})"))
                    .collect();
                out.push_str(&format!(
                    "impl core::clone::Clone for {name} {{ fn clone(&self) -> Self {{ Self {{ {} }} }} }}\n",
                    inits.join(", ")
                ));
            } else {
                let inits: Vec<String> = (0..tuple_fields).map(|i| format!("core::clone::Clone::clone(&self.{i})")).collect();
                out.push_str(&format!(
                    "impl core::clone::Clone for {name} {{ fn clone(&self) -> Self {{ Self({}) }} }}\n",
                    inits.join(", ")
                ));
            }
        }
        if wants_eq {
            if is_unit {
                out.push_str(&format!(
                    "impl core::cmp::PartialEq for {name} {{ fn eq(&self, _other: &Self) -> bool {{ true }} }}\n"
                ));
            } else if !named_fields.is_empty() {
                let checks: Vec<String> = named_fields.iter().map(|f| format!("self.{f} == other.{f}")).collect();
                out.push_str(&format!(
                    "impl core::cmp::PartialEq for {name} {{ fn eq(&self, other: &Self) -> bool {{ {} }} }}\n",
                    checks.join(" && ")
                ));
            } else {
                let checks: Vec<String> = (0..tuple_fields).map(|i| format!("self.{i} == other.{i}")).collect();
                out.push_str(&format!(
                    "impl core::cmp::PartialEq for {name} {{ fn eq(&self, other: &Self) -> bool {{ {} }} }}\n",
                    checks.join(" && ")
                ));
            }
        }
    }
    out
}

pub fn parse_file(path: &str, source: String) -> Result<SourceFile, String> {
    parse_edition(path, source, nanorust_syntax::Edition::E2024)
}

pub fn parse_edition(path: &str, source: String, edition: nanorust_syntax::Edition) -> Result<SourceFile, String> {
    let mut file = nanorust_syntax::File::default();
    if let Some(error) = file.parse(&source, edition) {
        return Err(format!("{path}: parse error {error:?}"));
    }
    Ok(SourceFile {
        path: path.to_string(),
        source,
        file,
    })
}

pub fn build(root: SourceFile, load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>, clock: &mut dyn FnMut() -> u64) -> R<Program> {
    let mut world = World::new();
    let mut items = Items::default();
    let root_node = root.file.ast.root();
    items.push_file(root, String::new());
    collect(&mut world, &mut items, 0, root_node, 0, load)?;
    lower_signatures(&mut world, &mut items)?;
    let mut module = Module::new();
    let mut checked: Vec<Typeck> = Vec::new();
    let mut outcomes = Vec::new();
    let start = clock();
    for def in items.bodies.clone() {
        let mut cx = Cx::new(&mut world, &items, def);
        match cx.check_fn() {
            Ok(()) => checked.push(cx.t),
            Err(error) => outcomes.push(Outcome { def, result: Err(error) }),
        }
    }
    let check_ns = clock() - start;
    let mut ctx = Ctx::new(items.files.iter().map(|file| file.path.clone()).collect());
    for def in items.bodies.clone() {
        if !matches!(world.kind(def), DefKind::Fn | DefKind::AssocFn)
            || world.def_ty[def as usize].is_none()
            || world.def_params[def as usize] != 0
        {
            continue;
        }
        let sig_ty = world.def_ty[def as usize];
        let Ok((sig, args, ret)) = fn_abi(&mut world, sig_ty) else {
            continue;
        };
        let name = world.path(def);
        let has_body = checked.iter().any(|t| t.def == def);
        let linkage = if has_body { Linkage::Export } else { Linkage::Import };
        let func = module.declare_func(&name, sig.clone(), linkage, Visibility::Default);
        ctx.fns.insert(
            def,
            FnAbi {
                can_unwind: false,
                func,
                args,
                ret,
                sig,
                arg_casts: Vec::new(),
                ret_cast: Vec::new(),
            },
        );
    }
    let start = clock();
    for t in &checked {
        let file = items.def_file[&t.def];
        let src = items.files[file as usize].src();
        let result = Lower::new(&mut world, src, t, &mut module, &mut ctx).and_then(|lower| lower.lower_fn());
        match result {
            Ok(body) => {
                let func = ctx.fns[&t.def].func;
                module.funcs[func.index()].body = Some(body);
                outcomes.push(Outcome {
                    def: t.def,
                    result: Ok(()),
                });
            }
            Err(error) => {
                if let Some(abi) = ctx.fns.get(&t.def) {
                    module.funcs[abi.func.index()].linkage = Linkage::Import;
                }
                outcomes.push(Outcome {
                    def: t.def,
                    result: Err(error),
                });
            }
        }
    }
    let lower_ns = clock() - start;
    outcomes.sort_by_key(|outcome| outcome.def);
    Ok(Program {
        world,
        items,
        module,
        outcomes,
        check_ns,
        lower_ns,
    })
}

pub fn build_crate_with_deps(
    root: SourceFile,
    load: &mut dyn FnMut(&str, &str, &str) -> Option<SourceFile>,
    deps: Vec<&'static [u8]>,
    config: ColdConfig,
) -> R<ColdProgram> {
    let mut world = World::new();
    world.overflow_checks = config.overflow_checks;
    world.panic_symbols = config.panic_symbols;
    if !deps.is_empty() {
        world
            .load_records(deps, None)
            .map_err(|_| Error::Unsupported("export record", u32::MAX))?;
        let mut layout_recs = Vec::new();
        for (idx, rec) in world.ext.recs.iter().enumerate() {
            if rec.rows(nanorust_export::S::LayTy) > 0 {
                layout_recs.push(idx as u16);
            }
        }
        world.ext.layout_recs = layout_recs;
    }
    let mut items = Items {
        cfg: config.cfg,
        ..Items::default()
    };
    let root_node = root.file.ast.root();
    items.push_file(root, String::new());
    collect(&mut world, &mut items, 0, root_node, 0, load)?;
    lower_signatures(&mut world, &mut items)?;
    let signature_errors = items.signature_errors.len();

    let mut checked_map: BTreeMap<u32, Typeck> = BTreeMap::new();
    let mut refused = Vec::new();
    let bodies = items.bodies.len();
    for def in items.bodies.clone() {
        let mut cx = Cx::new(&mut world, &items, def);
        match cx.check_fn() {
            Ok(()) => {
                checked_map.insert(def, cx.t);
            }
            Err(error) => refused.push((world.path(def), error)),
        }
    }
    let checked = checked_map.len();

    let mut module = Module::new();
    let file_names: Vec<String> = items.files.iter().map(|f| f.path.clone()).collect();
    let mut ctx = Ctx::new(file_names);
    ctx.crate_name = config.crate_name.clone();
    ctx.allow_cold_mono = true;
    ctx.allow_extern_import = true;

    for def in 0..world.def_kind.len() as u32 {
        if world.ext.def_src.contains_key(&def)
            || !matches!(world.kind(def), DefKind::Fn | DefKind::AssocFn)
            || world.def_ty[def as usize].is_none()
            || world.def_params[def as usize] != 0
        {
            continue;
        }
        let sig_ty = world.def_ty[def as usize];
        let Ok((sig, args, ret)) = fn_abi(&mut world, sig_ty) else {
            continue;
        };
        let path = world.path(def);
        let symbol = if path == "crate::main" {
            "main".to_string()
        } else {
            cold_fn_symbol(&config.crate_name, &world, def, &[])
        };
        let linkage = if checked_map.contains_key(&def) {
            Linkage::Export
        } else {
            Linkage::Import
        };
        let func = match module.func_by_name(&symbol) {
            Some(func) => func,
            None => module.declare_func(&symbol, sig.clone(), linkage, Visibility::Default),
        };
        ctx.fns.insert(
            def,
            FnAbi {
                can_unwind: true,
                func,
                args,
                ret,
                sig,
                arg_casts: Vec::new(),
                ret_cast: Vec::new(),
            },
        );
    }

    let mut lowered = 0usize;
    for (&def, t) in &checked_map {
        if world.def_params[def as usize] != 0 {
            continue;
        }
        let Some(abi) = ctx.fns.get(&def).cloned() else {
            refused.push((world.path(def), Error::Unsupported("fn without an ABI", u32::MAX)));
            continue;
        };
        let file = items.def_file[&def];
        let src = items.files[file as usize].src();
        match Lower::new(&mut world, src, t, &mut module, &mut ctx).and_then(|l| l.lower_fn()) {
            Ok(body) => {
                module.funcs[abi.func.index()].body = Some(body);
                match nanorust_ir::verify_function(&module, abi.func) {
                    Ok(()) => {
                        lowered += 1;
                    }
                    Err(error) => {
                        module.funcs[abi.func.index()].body = None;
                        module.funcs[abi.func.index()].linkage = Linkage::Import;
                        refused.push((world.path(def), Error::Missing(format!("ir verify: {error:?}"))));
                    }
                }
            }
            Err(error) => {
                module.funcs[abi.func.index()].linkage = Linkage::Import;
                refused.push((world.path(def), error));
            }
        }
    }

    let mut monomorphized = 0usize;
    let mut per_def_instances: HashMap<u32, usize> = HashMap::new();
    let mut cursor = 0usize;
    while cursor < ctx.mono_queue.len() {
        let (def, subst, abi) = ctx.mono_queue[cursor].clone();
        cursor += 1;
        let count = per_def_instances.entry(def).or_insert(0);
        if *count >= 64 {
            continue;
        }
        *count += 1;
        let Some(t) = checked_map.get(&def) else {
            continue;
        };
        let file = items.def_file[&def];
        let src = items.files[file as usize].src();
        match Lower::instance(&mut world, src, t, &mut module, &mut ctx, abi.clone(), subst).and_then(|l| l.lower_fn()) {
            Ok(body) => {
                module.funcs[abi.func.index()].linkage = Linkage::Export;
                module.funcs[abi.func.index()].body = Some(body);
                match nanorust_ir::verify_function(&module, abi.func) {
                    Ok(()) => {
                        monomorphized += 1;
                    }
                    Err(error) => {
                        module.funcs[abi.func.index()].body = None;
                        module.funcs[abi.func.index()].linkage = Linkage::Import;
                        refused.push((world.path(def), Error::Missing(format!("ir verify: {error:?}"))));
                    }
                }
            }
            Err(error) => {
                module.funcs[abi.func.index()].linkage = Linkage::Import;
                refused.push((world.path(def), error));
            }
        }
    }

    Ok(ColdProgram {
        world,
        items,
        module,
        bodies,
        checked,
        lowered,
        monomorphized,
        unresolved_extern_calls: ctx.unresolved_extern_calls,
        signature_errors,
        refused,
    })
}
