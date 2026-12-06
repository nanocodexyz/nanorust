use crate::check::{Cx, Typeck};
use crate::collect::{Items, SourceFile, collect, lower_signatures};
use crate::lower::{Ctx, FnAbi, Lower, fn_abi};
use crate::world::{DefKind, World};
use crate::{Error, R};
use nanorust_ir::{Linkage, Module, Visibility};
use std::collections::HashMap;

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
    let mut ctx = Ctx {
        fns: HashMap::new(),
        imports: HashMap::new(),
        datas: HashMap::new(),
        location_datas: HashMap::new(),
        file_names: items.files.iter().map(|file| file.path.clone()).collect(),
    };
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
