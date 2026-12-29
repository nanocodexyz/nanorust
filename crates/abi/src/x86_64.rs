use crate::{Lowered, take_first_free, unsupported};
use nanorust_ir::{AbiParam, CallConv, ParamKind, Type};

pub const FRAME_ALIGN_MAX_BYTES: u32 = 1 << 29;
pub const RAX: u8 = 0;
pub const RCX: u8 = 1;
pub const RDX: u8 = 2;
pub const RBX: u8 = 3;
pub const RSP: u8 = 4;
pub const RBP: u8 = 5;
pub const RSI: u8 = 6;
pub const RDI: u8 = 7;
pub const R8: u8 = 8;
pub const R9: u8 = 9;
pub const R10: u8 = 10;
pub const R11: u8 = 11;
pub const R12: u8 = 12;
pub const R13: u8 = 13;
pub const R14: u8 = 14;
pub const R15: u8 = 15;
pub const GPR_COUNT: u8 = 16;
pub const XMM_COUNT: u8 = 16;
pub const INT_ARG_REGS: [u8; 6] = [RDI, RSI, RDX, RCX, R8, R9];
pub const FLOAT_ARG_REGS: u8 = 8;
pub const INT_RET_REGS: [u8; 2] = [RAX, RDX];
pub const FLOAT_RET_REGS: u8 = 2;
pub const PRESERVE_NONE_INT_ARG_REGS: [u8; 12] = [R12, R13, R14, R15, RDI, RSI, RDX, RCX, R8, R9, R11, RAX];
pub const CALLEE_SAVED_GPRS: [u8; 6] = [RBX, RBP, R12, R13, R14, R15];
pub const PRESERVE_NONE_CALLEE_SAVED_GPRS: [u8; 1] = [RBP];
pub const PRESERVE_MOST_CALLEE_SAVED_GPRS: [u8; 14] = [RBX, RBP, R12, R13, R14, R15, RCX, RSI, RDI, R8, R9, R10, RDX, RAX];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ArgLoc<R> {
    Int(R),
    IntPair(R, R),
    Float(u8),
    Stack { offset: u32 },
    StackPair { offset: u32 },
    ByVal { offset: u32, size: u32 },
    Vector(u8),
    StackVector { offset: u32 },
}

pub fn int_arg_regs(call_conv: CallConv) -> &'static [u8] {
    match call_conv {
        CallConv::PreserveNone => &PRESERVE_NONE_INT_ARG_REGS,
        _ => &INT_ARG_REGS,
    }
}

pub fn callee_saved_gprs(call_conv: CallConv) -> &'static [u8] {
    match call_conv {
        CallConv::PreserveNone => &PRESERVE_NONE_CALLEE_SAVED_GPRS,
        CallConv::PreserveMost => &PRESERVE_MOST_CALLEE_SAVED_GPRS[..12],
        CallConv::C => &CALLEE_SAVED_GPRS,
    }
}

pub fn defined_callee_saved_gprs(call_conv: CallConv, int_returns: usize) -> &'static [u8] {
    match call_conv {
        CallConv::PreserveMost => &PRESERVE_MOST_CALLEE_SAVED_GPRS[..PRESERVE_MOST_CALLEE_SAVED_GPRS.len() - int_returns.min(2)],
        _ => callee_saved_gprs(call_conv),
    }
}

pub fn clobbered_gprs(call_conv: CallConv) -> impl Iterator<Item = u8> {
    let saved = callee_saved_gprs(call_conv);
    (0..GPR_COUNT).filter(move |gpr| *gpr != RSP && !saved.contains(gpr))
}

pub fn classify_params<R: Copy>(
    call_conv: CallConv,
    params: &[AbiParam],
    reg: impl Fn(u8) -> R,
    mut push: impl FnMut(ArgLoc<R>),
) -> Lowered<u32> {
    let int_regs = int_arg_regs(call_conv);
    let narrow_regs =
        if call_conv == CallConv::PreserveNone && !nanorust_sim_core::armed(nanorust_sim_core::Canary::X86PreserveNoneNarrowArgs) {
            &INT_ARG_REGS[..]
        } else {
            int_regs
        };
    let mut used_int = 0u32;
    let mut next_float = 0u8;
    let mut stack: u32 = 0;
    for param in params {
        if let ParamKind::ByVal { size, align } = param.kind {
            if align > FRAME_ALIGN_MAX_BYTES {
                return unsupported(format!("byval parameter aligned to {align} bytes"));
            }
            stack = stack.next_multiple_of(align.max(8));
            push(ArgLoc::ByVal { offset: stack, size });
            stack += size.next_multiple_of(8);
            continue;
        }
        if (param.kind == ParamKind::Vector || param.ty == Type::V128) && next_float >= FLOAT_ARG_REGS {
            if param.ty == Type::V128 {
                stack = stack.next_multiple_of(16);
                push(ArgLoc::StackVector { offset: stack });
                stack += 16;
            } else if param.ty == Type::I128 {
                stack = stack.next_multiple_of(16);
                push(ArgLoc::StackPair { offset: stack });
                stack += 16;
            } else {
                push(ArgLoc::Stack { offset: stack });
                stack += 8;
            }
            continue;
        }
        if (param.kind == ParamKind::Vector || param.ty == Type::V128) && next_float < FLOAT_ARG_REGS {
            next_float += 1;
            push(ArgLoc::Vector(next_float - 1));
            continue;
        }
        let loc = match param.ty {
            Type::F32 | Type::F64 => {
                if next_float < FLOAT_ARG_REGS {
                    next_float += 1;
                    ArgLoc::Float(next_float - 1)
                } else {
                    stack += 8;
                    ArgLoc::Stack { offset: stack - 8 }
                }
            }
            Type::I128 => {
                if int_regs.iter().filter(|&&gpr| used_int & 1 << gpr == 0).count() >= 2
                    && let Some(lo) = take_first_free(int_regs, &mut used_int)
                    && let Some(hi) = take_first_free(int_regs, &mut used_int)
                {
                    ArgLoc::IntPair(reg(lo), reg(hi))
                } else {
                    stack = stack.next_multiple_of(16) + 16;
                    ArgLoc::StackPair { offset: stack - 16 }
                }
            }
            _ => {
                let regs = if matches!(param.ty, Type::I8 | Type::I16) {
                    narrow_regs
                } else {
                    int_regs
                };
                if let Some(gpr) = take_first_free(regs, &mut used_int) {
                    ArgLoc::Int(reg(gpr))
                } else {
                    stack += 8;
                    ArgLoc::Stack { offset: stack - 8 }
                }
            }
        };
        push(loc);
    }
    Ok(stack.next_multiple_of(16))
}

pub fn classify_returns<R: Copy>(returns: &[AbiParam], reg: impl Fn(u8) -> R, mut push: impl FnMut(ArgLoc<R>)) -> Lowered<()> {
    let mut next_int = 0usize;
    let mut next_float = 0u8;
    for ret in returns {
        if ret.kind == ParamKind::Vector || ret.ty == Type::V128 {
            if next_float >= FLOAT_RET_REGS {
                return unsupported("more than two vector or float return values");
            }
            next_float += 1;
            push(ArgLoc::Vector(next_float - 1));
            continue;
        }
        let loc = match ret.ty {
            Type::F32 | Type::F64 => {
                if next_float >= FLOAT_RET_REGS {
                    return unsupported("more than two float return values");
                }
                next_float += 1;
                ArgLoc::Float(next_float - 1)
            }
            Type::I128 => {
                if next_int != 0 {
                    return unsupported("128-bit return after other integer returns");
                }
                next_int = 2;
                ArgLoc::IntPair(reg(INT_RET_REGS[0]), reg(INT_RET_REGS[1]))
            }
            _ => {
                if next_int >= INT_RET_REGS.len() {
                    return unsupported("more than two integer return values");
                }
                next_int += 1;
                ArgLoc::Int(reg(INT_RET_REGS[next_int - 1]))
            }
        };
        push(loc);
    }
    Ok(())
}
