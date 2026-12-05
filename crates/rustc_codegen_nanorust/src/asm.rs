use crate::lower::{FunctionCx, R, unsupported};
use crate::place::CValue;
use nanorust_ir::{AtomicOrdering, Linkage, MemFlags, Signature, Type, Visibility};
use rustc_abi::BackendRepr;
use rustc_ast::{InlineAsmOptions, InlineAsmTemplatePiece};
use rustc_middle::mir::{BasicBlock, InlineAsmOperand};
use rustc_target::asm::InlineAsmRegOrRegClass;

pub fn strip_comments(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        if let Some(after) = rest.strip_prefix("/*") {
            match after.find("*/") {
                Some(end) => rest = &after[end + 2..],
                None => rest = "",
            }
            continue;
        }
        if rest.starts_with('#') || rest.starts_with("//") {
            match rest.find('\n') {
                Some(end) => rest = &rest[end..],
                None => rest = "",
            }
            continue;
        }
        out.push(c);
        rest = &rest[c.len_utf8()..];
    }
    out
}

pub fn template_text(template: &[InlineAsmTemplatePiece]) -> String {
    let mut text = String::new();
    for piece in template {
        match piece {
            InlineAsmTemplatePiece::String(s) => text.push_str(s),
            InlineAsmTemplatePiece::Placeholder { operand_idx, .. } => text.push_str(&format!("{{{operand_idx}}}")),
        }
    }
    text
}

pub fn lower_inline_asm<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    template: &[InlineAsmTemplatePiece],
    operands: &[InlineAsmOperand<'tcx>],
    options: InlineAsmOptions,
    targets: &[BasicBlock],
) -> R<()> {
    let code = strip_comments(&template_text(template));
    if !code.trim().is_empty() {
        return lower_assembled(fx, template, operands, options, targets);
    }
    for operand in operands {
        match operand {
            InlineAsmOperand::In { value, .. } => {
                fx.lower_operand(value)?;
            }
            InlineAsmOperand::InOut { in_value, out_place, .. } => {
                let value = fx.lower_operand(in_value)?;
                if let Some(place) = out_place {
                    let place = fx.lower_place(*place)?;
                    place.write_cvalue(fx, value)?;
                }
            }
            InlineAsmOperand::Out { .. }
            | InlineAsmOperand::Const { .. }
            | InlineAsmOperand::SymFn { .. }
            | InlineAsmOperand::SymStatic { .. } => {}
            InlineAsmOperand::Label { .. } => return unsupported("inline assembly with labels"),
        }
    }
    if !options.contains(InlineAsmOptions::NOMEM) {
        fx.b.fence(AtomicOrdering::AcqRel);
    }
    match targets.first() {
        Some(target) => {
            let block = fx.block(*target);
            fx.b.jump(block, &[]);
        }
        None => fx.b.unreachable(),
    }
    Ok(())
}

fn operand_type<'tcx>(fx: &FunctionCx<'_, 'tcx>, layout: rustc_middle::ty::layout::TyAndLayout<'tcx>) -> R<Type> {
    match layout.backend_repr {
        BackendRepr::Scalar(scalar) => {
            let ty = crate::module::scalar_type(fx.tcx, scalar)?;
            if ty.is_float() || ty == Type::I128 {
                return unsupported(format!("inline assembly operand of type {}", layout.ty));
            }
            Ok(ty)
        }
        _ => unsupported(format!("inline assembly operand of type {}", layout.ty)),
    }
}

fn constraint(reg: &InlineAsmRegOrRegClass) -> R<nanorust_asm::Constraint> {
    match reg {
        InlineAsmRegOrRegClass::Reg(reg) => Ok(nanorust_asm::Constraint::Explicit(reg.name().to_string())),
        InlineAsmRegOrRegClass::RegClass(class) => match class.name().as_str() {
            "reg" => Ok(nanorust_asm::Constraint::Class(nanorust_asm::Class::Reg)),
            "reg_abcd" => Ok(nanorust_asm::Constraint::Class(nanorust_asm::Class::RegAbcd)),
            other => unsupported(format!("inline assembly register class {other}")),
        },
    }
}

fn lower_assembled<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    template: &[InlineAsmTemplatePiece],
    operands: &[InlineAsmOperand<'tcx>],
    options: InlineAsmOptions,
    targets: &[BasicBlock],
) -> R<()> {
    if fx.tcx.sess.target.arch != rustc_target::spec::Arch::X86_64 {
        return unsupported("inline assembly on this architecture");
    }
    let mut specs = Vec::with_capacity(operands.len());
    let mut inputs: Vec<(usize, CValue<'tcx>)> = Vec::new();
    let mut outputs: Vec<(usize, crate::place::CPlace<'tcx>)> = Vec::new();
    for (index, operand) in operands.iter().enumerate() {
        let spec = match operand {
            InlineAsmOperand::In { reg, value } => {
                let value = fx.lower_operand(value)?;
                operand_type(fx, value.layout)?;
                inputs.push((index, value));
                nanorust_asm::Operand {
                    constraint: constraint(reg)?,
                    input: true,
                    output: false,
                    late: false,
                    clobber_only: false,
                    constant: None,
                }
            }
            InlineAsmOperand::Out { reg, late, place } => {
                let clobber_only = place.is_none();
                if let Some(place) = place {
                    let place = fx.lower_place(*place)?;
                    operand_type(fx, place.layout)?;
                    outputs.push((index, place));
                }
                let constraint = match (reg, clobber_only) {
                    (InlineAsmRegOrRegClass::Reg(reg), true) => nanorust_asm::Constraint::Explicit(reg.name().to_string()),
                    _ => constraint(reg)?,
                };
                nanorust_asm::Operand {
                    constraint,
                    input: false,
                    output: true,
                    late: *late,
                    clobber_only,
                    constant: None,
                }
            }
            InlineAsmOperand::InOut {
                reg,
                late,
                in_value,
                out_place,
            } => {
                let value = fx.lower_operand(in_value)?;
                operand_type(fx, value.layout)?;
                inputs.push((index, value));
                if let Some(place) = out_place {
                    let place = fx.lower_place(*place)?;
                    operand_type(fx, place.layout)?;
                    outputs.push((index, place));
                }
                nanorust_asm::Operand {
                    constraint: constraint(reg)?,
                    input: true,
                    output: true,
                    late: *late,
                    clobber_only: out_place.is_none(),
                    constant: None,
                }
            }
            InlineAsmOperand::Const { value } => {
                let evaluated = fx.monomorphize(value.const_);
                let Ok(rustc_middle::mir::ConstValue::Scalar(rustc_middle::mir::interpret::Scalar::Int(int))) =
                    evaluated.eval(fx.tcx, rustc_middle::ty::TypingEnv::fully_monomorphized(), value.span)
                else {
                    return unsupported("inline assembly const operand");
                };
                let raw = int.to_bits(int.size());
                let bits = if crate::num::is_signed(evaluated.ty()) {
                    int.size().sign_extend(raw)
                } else {
                    raw as i128
                };
                nanorust_asm::Operand {
                    constraint: nanorust_asm::Constraint::Class(nanorust_asm::Class::Reg),
                    input: false,
                    output: false,
                    late: false,
                    clobber_only: false,
                    constant: Some(bits),
                }
            }
            InlineAsmOperand::SymFn { .. } | InlineAsmOperand::SymStatic { .. } => return unsupported("inline assembly sym operand"),
            InlineAsmOperand::Label { .. } => return unsupported("inline assembly with labels"),
        };
        specs.push(spec);
    }
    let pieces = template
        .iter()
        .map(|piece| match piece {
            InlineAsmTemplatePiece::String(s) => nanorust_asm::Piece::Text(s.to_string()),
            InlineAsmTemplatePiece::Placeholder { operand_idx, modifier, .. } => nanorust_asm::Piece::Placeholder {
                operand: *operand_idx,
                modifier: *modifier,
            },
        })
        .collect();
    let block = nanorust_asm::Block {
        pieces,
        operands: specs,
        att_syntax: options.contains(InlineAsmOptions::ATT_SYNTAX),
        noreturn: options.contains(InlineAsmOptions::NORETURN),
    };
    let helper = match nanorust_asm::assemble_helper(&block) {
        Ok(helper) => helper,
        Err(error) => return unsupported(error.to_string()),
    };
    let sig = Signature::new(&[Type::Ptr, Type::Ptr], &[]);
    let index = fx.mcx.precompiled.len();
    let name = format!("{}.nanorust_asm.{index}", fx.mcx.symbol_name(fx.instance));
    let func = fx.mcx.declare_func(&name, sig, Linkage::Import, Visibility::Default)?;
    fx.mcx.precompiled.insert(name, helper.code);
    let slots = (operands.len().max(1) * 8) as u64;
    let input_buffer = fx.stack_slot(slots, 8)?;
    let output_buffer = fx.stack_slot(slots, 8)?;
    for (index, value) in inputs {
        let scalar = value.load_scalar(fx)?;
        let ty = fx.b.body.value_type(scalar);
        let wide = if ty == Type::Ptr {
            fx.convert(scalar, Type::I64)?
        } else {
            fx.convert_int(scalar, Type::I64, false)?
        };
        fx.b.store(MemFlags::aligned(8), wide, input_buffer, (index * 8) as i32);
    }
    fx.b.call(func, &[input_buffer, output_buffer], &[]);
    if block.noreturn || targets.is_empty() {
        fx.b.unreachable();
        return Ok(());
    }
    for (index, place) in outputs {
        let ty = operand_type(fx, place.layout)?;
        let wide = fx.b.load(Type::I64, MemFlags::aligned(8), output_buffer, (index * 8) as i32);
        let value = if ty == Type::Ptr {
            fx.convert(wide, Type::Ptr)?
        } else {
            fx.convert_int(wide, ty, false)?
        };
        place.write_cvalue(fx, CValue::by_val(value, place.layout))?;
    }
    let block = fx.block(targets[0]);
    fx.b.jump(block, &[]);
    Ok(())
}
