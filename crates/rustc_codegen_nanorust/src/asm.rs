use crate::lower::{FunctionCx, R, unsupported};
use nanorust_ir::AtomicOrdering;
use rustc_ast::{InlineAsmOptions, InlineAsmTemplatePiece};
use rustc_middle::mir::{BasicBlock, InlineAsmOperand};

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
        return unsupported("inline assembly");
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
