use crate::entity::{BlockCall, DataId, FuncId, Inst};
use crate::function::Body;
use crate::inst::{Callee, InstData, MemFlags, ValueList};
use crate::module::{AbiParam, Data, DataInit, Module, ParamKind, Signature, SymbolRef};
use std::fmt::Write;

pub fn print_module(module: &Module) -> String {
    let mut out = String::new();
    for (id, sig) in module.sigs.iter_enumerated() {
        let _ = writeln!(out, "{id} = {}", sig_text(sig));
    }
    for (id, data) in module.datas.iter_enumerated() {
        print_data(&mut out, id, data);
    }
    for func in module.funcs.indices() {
        out.push_str(&print_function(module, func));
    }
    out
}

pub(crate) fn quote(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for byte in text.bytes() {
        match byte {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            0x21..=0x7e | b' ' => out.push(byte as char),
            _ => {
                let _ = write!(out, "\\x{byte:02x}");
            }
        }
    }
    out.push('"');
    out
}

fn param_text(param: &AbiParam) -> String {
    match param.kind {
        ParamKind::Plain => param.ty.name().to_string(),
        ParamKind::Zext => format!("{} zext", param.ty),
        ParamKind::Sext => format!("{} sext", param.ty),
        ParamKind::Sret => format!("{} sret", param.ty),
        ParamKind::NoAlias { bytes: 0 } => format!("{} noalias", param.ty),
        ParamKind::NoAlias { bytes } => format!("{} noalias({bytes})", param.ty),
        ParamKind::Vector => format!("{} vector", param.ty),
        ParamKind::ByVal { size, align } => format!("{} byval({size}, {align})", param.ty),
    }
}

fn sig_text(sig: &Signature) -> String {
    let mut params: Vec<String> = sig.params.iter().map(param_text).collect();
    if let Some(fixed) = sig.variadic {
        params.insert((fixed as usize).min(params.len()), "...".to_string());
    }
    let returns: Vec<String> = sig.returns.iter().map(param_text).collect();
    format!("{} ({}) -> ({})", sig.call_conv, params.join(", "), returns.join(", "))
}

fn print_data(out: &mut String, id: DataId, data: &Data) {
    let _ = write!(
        out,
        "data {id} {} {} {} align {} {}",
        quote(&data.name),
        data.linkage,
        data.visibility,
        data.align,
        if data.mutable { "mut" } else { "const" }
    );
    if data.tls {
        out.push_str(" tls");
    }
    if let Some(section) = &data.section {
        out.push_str(" section ");
        out.push_str(&quote(section));
    }
    match &data.init {
        None => {}
        Some(DataInit::Zeros(size)) => {
            let _ = write!(out, " zeros {size}");
        }
        Some(DataInit::Alias(target)) => {
            let _ = write!(out, " alias {target}");
        }
        Some(DataInit::Bytes { bytes, relocs }) => {
            out.push_str(" bytes \"");
            for byte in bytes {
                let _ = write!(out, "{byte:02x}");
            }
            out.push('"');
            if !relocs.is_empty() {
                out.push_str(" relocs [");
                for (position, reloc) in relocs.iter().enumerate() {
                    if position > 0 {
                        out.push_str(", ");
                    }
                    let target = match reloc.target {
                        SymbolRef::Func(func) => func.to_string(),
                        SymbolRef::Data(data) => data.to_string(),
                    };
                    let _ = write!(out, "{}: {target} + {}", reloc.offset, reloc.addend);
                }
                out.push(']');
            }
        }
    }
    out.push('\n');
}

pub fn print_function(module: &Module, func: FuncId) -> String {
    let function = module.func(func);
    let mut out = String::new();
    let _ = write!(
        out,
        "func {func} {} {} {} {}",
        quote(&function.name),
        function.linkage,
        function.visibility,
        sig_text(&function.sig)
    );
    if function.target_features != 0 {
        let _ = write!(out, " features 0x{:x}", function.target_features);
    }
    if function.inline != crate::module::InlineHint::None {
        let _ = write!(out, " {}", function.inline);
    }
    if function.cold {
        out.push_str(" cold");
    }
    let Some(body) = &function.body else {
        out.push('\n');
        return out;
    };
    out.push_str(" {\n");
    for (index, slot) in body.slots.iter().enumerate() {
        let _ = writeln!(out, "    ss{index} = slot {} align {}", slot.size, slot.align);
    }
    for block in &body.layout {
        let data = &body.blocks[*block];
        out.push_str(&block.to_string());
        if !data.params.is_empty() {
            out.push('(');
            for (position, param) in data.params.iter().enumerate() {
                if position > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "{param}: {}", body.value_type(*param));
            }
            out.push(')');
        }
        if data.cold {
            out.push_str(" cold");
        }
        if data.catch {
            out.push_str(" catch");
        }
        out.push_str(":\n");
        for inst in &data.insts {
            out.push_str("    ");
            print_inst(&mut out, body, *inst);
            out.push('\n');
        }
    }
    out.push_str("}\n");
    out
}

fn values_text(body: &Body, list: ValueList) -> String {
    let parts: Vec<String> = body.list(list).iter().map(|value| value.to_string()).collect();
    parts.join(", ")
}

fn block_call_text(body: &Body, call: BlockCall) -> String {
    let data = body.block_call(call);
    if data.args.is_empty() {
        data.block.to_string()
    } else {
        format!("{}({})", data.block, values_text(body, data.args))
    }
}

fn mem_text(flags: MemFlags) -> String {
    let mut out = format!(" align {}", flags.align());
    if flags.volatile {
        out.push_str(" volatile");
    }
    out
}

fn callee_text(body: &Body, callee: Callee, args: ValueList) -> String {
    let values = body.list(args);
    match callee {
        Callee::Direct(func) => format!("{func}({})", join(values)),
        Callee::Indirect(sig) => format!("{sig} {}({})", values[0], join(&values[1..])),
    }
}

fn join(values: &[crate::entity::Value]) -> String {
    let parts: Vec<String> = values.iter().map(|value| value.to_string()).collect();
    parts.join(", ")
}

pub(crate) fn print_inst(out: &mut String, body: &Body, inst: Inst) {
    let results = body.inst_results(inst);
    if !results.is_empty() {
        let _ = write!(out, "{} = ", join(results));
    }
    let data = body.insts[inst];
    let name = data.opcode_name();
    let result_ty = results.first().map(|value| body.value_type(*value));
    let _ = match data {
        InstData::Iconst { ty, imm } => write!(out, "{name}.{ty} {}", ty.sign_extend(imm)),
        InstData::Fconst { ty, bits } => write!(out, "{name}.{ty} 0x{bits:x}"),
        InstData::Unary { arg, .. } => write!(out, "{name}.{} {arg}", result_ty.expect("unary result")),
        InstData::Binary { args, .. } | InstData::Overflow { args, .. } => {
            write!(out, "{name}.{} {}, {}", result_ty.expect("binary result"), args[0], args[1])
        }
        InstData::Icmp { cond, args } => write!(out, "{name} {cond} {}, {}", args[0], args[1]),
        InstData::Fcmp { cond, args } => write!(out, "{name} {cond} {}, {}", args[0], args[1]),
        InstData::Select { args } => {
            write!(
                out,
                "{name}.{} {}, {}, {}",
                result_ty.expect("select result"),
                args[0],
                args[1],
                args[2]
            )
        }
        InstData::Cast { to, arg, .. } => write!(out, "{name}.{to} {arg}"),
        InstData::Load { ty, flags, offset, addr } => write!(out, "{name}.{ty} [{addr} + {offset}]{}", mem_text(flags)),
        InstData::Store { flags, offset, args } => write!(out, "{name} {}, [{} + {offset}]{}", args[0], args[1], mem_text(flags)),
        InstData::StackAddr { slot, offset } => write!(out, "{name} {slot} + {offset}"),
        InstData::FuncAddr { func } => write!(out, "{name} {func}"),
        InstData::DataAddr { data, offset } => write!(out, "{name} {data} + {offset}"),
        InstData::TlsAddr { data } => write!(out, "{name} {data}"),
        InstData::Call { callee, args } | InstData::TailCall { callee, args } => {
            write!(out, "{name} {}", callee_text(body, callee, args))
        }
        InstData::Memcpy { args } | InstData::Memmove { args } | InstData::Memset { args } => {
            write!(out, "{name} {}, {}, {}", args[0], args[1], args[2])
        }
        InstData::AtomicLoad { ty, order, addr } => write!(out, "{name}.{ty} {order} {addr}"),
        InstData::AtomicStore { order, args } => write!(out, "{name} {order} {}, {}", args[0], args[1]),
        InstData::AtomicRmw { ty, op, order, args } => write!(out, "{name}.{ty} {op} {order} {}, {}", args[0], args[1]),
        InstData::AtomicCas {
            ty,
            success,
            failure,
            args,
        } => {
            write!(out, "{name}.{ty} {success} {failure} {}, {}, {}", args[0], args[1], args[2])
        }
        InstData::Fence { order } => write!(out, "{name} {order}"),
        InstData::Jump { dest } => write!(out, "{name} {}", block_call_text(body, dest)),
        InstData::Brif {
            cond,
            then_dest,
            else_dest,
        } => {
            write!(
                out,
                "{name} {cond}, {}, {}",
                block_call_text(body, then_dest),
                block_call_text(body, else_dest)
            )
        }
        InstData::Switch { arg, table } => {
            let data = &body.jump_tables[table];
            let cases: Vec<String> = data
                .cases
                .iter()
                .map(|(case, call)| format!("{case}: {}", block_call_text(body, *call)))
                .collect();
            write!(out, "{name} {arg}, [{}], {}", cases.join(", "), block_call_text(body, data.default))
        }
        InstData::Return { args } => {
            if args.is_empty() {
                write!(out, "{name}")
            } else {
                write!(out, "{name} {}", values_text(body, args))
            }
        }
        InstData::Unreachable | InstData::Trap => write!(out, "{name}"),
        InstData::Vector { lanes, args, .. } | InstData::VectorShift { lanes, args, .. } => {
            write!(out, "{name}.{lanes} {}, {}", args[0], args[1])
        }
        InstData::Splat { lanes, arg } | InstData::Movemask { lanes, arg } | InstData::VectorReduce { lanes, arg, .. } => {
            write!(out, "{name}.{lanes} {arg}")
        }
        InstData::ExtractLane { lanes, lane, arg } => write!(out, "{name}.{lanes} {arg}, {lane}"),
        InstData::InsertLane { lanes, lane, args } => write!(out, "{name}.{lanes} {}, {}, {lane}", args[0], args[1]),
        InstData::Shuffle { args, mask } => {
            let bytes: Vec<String> = body.shuffles[mask as usize].iter().map(|byte| byte.to_string()).collect();
            write!(out, "{name} {}, {}, [{}]", args[0], args[1], bytes.join(", "))
        }
        InstData::Arm { op, args } => write!(out, "{name}.{op} {}", values_text(body, args)),
        InstData::Kernel { kernel, args } => write!(out, "{name}.{kernel} {}", values_text(body, args)),
        InstData::X86 { op, imm, args } => {
            if op.takes_imm() {
                write!(out, "{name}.{op} {}, {imm}", values_text(body, args))
            } else {
                write!(out, "{name}.{op} {}", values_text(body, args))
            }
        }
        InstData::Invoke {
            callee,
            args,
            normal,
            cleanup,
        } => write!(
            out,
            "{name} {}, {}, {}",
            callee_text(body, callee, args),
            block_call_text(body, normal),
            block_call_text(body, cleanup)
        ),
    };
}
