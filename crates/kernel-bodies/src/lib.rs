mod emit;
mod u256;

use nanorust_ir::{FunctionBuilder, InlineHint, InstData, Kernel, Linkage, Module, Signature, Visibility};

pub fn add_used(module: &mut Module) {
    loop {
        let mut used: Vec<Kernel> = Vec::new();
        for function in module.funcs.iter() {
            let Some(body) = &function.body else {
                continue;
            };
            for inst in body.insts.iter() {
                if let InstData::Kernel { kernel, .. } = inst
                    && kernel.info().body.is_some()
                    && !used.contains(kernel)
                {
                    used.push(*kernel);
                }
            }
        }
        let mut added = false;
        for kernel in used {
            if define(module, kernel) {
                added = true;
            }
        }
        if !added {
            break;
        }
    }
}

pub fn body_of(kernel: Kernel) -> Option<(Signature, nanorust_ir::Body)> {
    let info = kernel.info();
    info.body?;
    let sig = Signature::new(info.operands, info.results);
    let mut builder = FunctionBuilder::new(&sig);
    match kernel {
        Kernel::U256DivRem => u256::div_rem(&mut builder),
        Kernel::U256AddMod => u256::addmod(&mut builder),
        Kernel::U256MulMod => u256::mulmod(&mut builder),
        Kernel::U256Exp => u256::exp(&mut builder),
        _ => unreachable!("kernel {kernel} has no out-of-line body"),
    }
    Some((sig, builder.finish()))
}

fn define(module: &mut Module, kernel: Kernel) -> bool {
    let name = kernel.info().body.expect("kernel has an out-of-line body");
    let existing = module.func_by_name(name);
    if existing.is_some_and(|id| module.funcs[id].body.is_some()) {
        return false;
    }
    let (sig, body) = body_of(kernel).expect("kernel has an out-of-line body");
    let id = existing.unwrap_or_else(|| module.declare_func(name, sig.clone(), Linkage::Weak, Visibility::Hidden));
    assert_eq!(module.funcs[id].sig, sig, "kernel body {name} keeps its signature");
    let function = &mut module.funcs[id];
    function.linkage = Linkage::Weak;
    function.visibility = Visibility::Hidden;
    function.inline = InlineHint::Never;
    function.body = Some(body);
    true
}
