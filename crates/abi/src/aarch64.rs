use crate::{FRAME_ALIGN_MAX_BYTES, Lowered, STACK_ALIGN_BYTES, unsupported};
use nanorust_ir::{AbiParam, CallConv, ParamKind, Type};

pub const INT_ARG_REGS: u8 = 8;
pub const FLOAT_ARG_REGS: u8 = 8;
pub const INDIRECT_RESULT_REG: u8 = 8;
pub const PRESERVE_NONE_INT_REGS: [u8; 24] = [
    20, 21, 22, 23, 24, 25, 26, 27, 28, 0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 9, 15,
];
pub const PRESERVE_NONE_NARROW_INT_REGS: [u8; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
pub const CALLER_SAVED_INTS: [u8; 19] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 30];
pub const CALLER_SAVED_FLOATS: [u8; 24] = [
    0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
];
pub const CALLEE_SAVED_FLOAT_LOW_HALVES: [u8; 8] = [8, 9, 10, 11, 12, 13, 14, 15];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Abi {
    Aapcs64,
    Darwin,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ArgLoc {
    Int(u8),
    IntPair(u8, u8),
    IntAndStack { reg: u8, offset: u32 },
    Float(u8),
    Stack { offset: u32 },
    StackPair { offset: u32 },
    ByVal { offset: u32, size: u32 },
}

fn stack_slot(abi: Abi, stack: &mut u32, ty: Type) -> u32 {
    let (size, align) = match abi {
        _ if ty == Type::V128 => (16, 16),
        Abi::Aapcs64 => (8, 8),
        Abi::Darwin => (ty.bytes(), ty.bytes()),
    };
    *stack = stack.next_multiple_of(align);
    let offset = *stack;
    *stack += size;
    offset
}

fn take_first_free(regs: &[u8], used: &mut u32) -> Option<u8> {
    for &reg in regs {
        let bit = 1u32 << reg;
        if (*used & bit) == 0 {
            *used |= bit;
            return Some(reg);
        }
    }
    None
}

pub fn classify_params(abi: Abi, params: &[AbiParam], variadic: Option<u32>, locs: &mut Vec<ArgLoc>) -> Lowered<u32> {
    classify_params_for(abi, CallConv::C, params, variadic, locs)
}

pub fn classify_params_for(
    abi: Abi,
    call_conv: CallConv,
    params: &[AbiParam],
    variadic: Option<u32>,
    locs: &mut Vec<ArgLoc>,
) -> Lowered<u32> {
    if call_conv == CallConv::PreserveNone {
        return classify_preserve_none_params(abi, params, variadic, locs);
    }
    locs.clear();
    let mut next_int = 0u8;
    let mut next_float = 0u8;
    let mut stack = 0u32;
    let fixed_count = variadic.map_or(params.len(), |n| n as usize);
    let mut variadic_started = false;
    for (index, param) in params.iter().enumerate() {
        let is_variadic = index >= fixed_count;
        if is_variadic && abi == Abi::Darwin {
            if !variadic_started {
                stack = stack.next_multiple_of(8);
                variadic_started = true;
            }
            if matches!(param.kind, ParamKind::ByVal { .. } | ParamKind::Sret) {
                return unsupported("variadic byval or sret parameter on Darwin");
            }
            let loc = match param.ty {
                Type::I128 => {
                    stack = stack.next_multiple_of(16);
                    let offset = stack;
                    stack += 16;
                    ArgLoc::StackPair { offset }
                }
                Type::V128 => {
                    stack = stack.next_multiple_of(16);
                    let offset = stack;
                    stack += 16;
                    ArgLoc::Stack { offset }
                }
                _ => {
                    stack = stack.next_multiple_of(8);
                    let offset = stack;
                    stack += 8;
                    ArgLoc::Stack { offset }
                }
            };
            locs.push(loc);
            continue;
        }
        if let ParamKind::ByVal { size, align } = param.kind {
            if align > FRAME_ALIGN_MAX_BYTES {
                return unsupported(format!("byval aligned to {align} bytes"));
            }
            let align = align.max(8);
            stack = stack.next_multiple_of(align);
            let offset = stack;
            stack += size.next_multiple_of(8);
            locs.push(ArgLoc::ByVal { offset, size });
            continue;
        }
        if param.kind == ParamKind::Sret {
            assert!(param.ty == Type::Ptr || param.ty == Type::I64);
            locs.push(ArgLoc::Int(INDIRECT_RESULT_REG));
            continue;
        }
        if param.kind == ParamKind::Vector && param.ty != Type::I64 {
            return unsupported(format!("vector argument of type {}", param.ty));
        }
        let float_class = param.kind == ParamKind::Vector || matches!(param.ty, Type::F32 | Type::F64 | Type::V128);
        let loc = match param.ty {
            _ if float_class => {
                if next_float < FLOAT_ARG_REGS {
                    let reg = next_float;
                    next_float += 1;
                    ArgLoc::Float(reg)
                } else {
                    ArgLoc::Stack {
                        offset: stack_slot(abi, &mut stack, param.ty),
                    }
                }
            }
            Type::I128 => {
                let aligned = if abi == Abi::Darwin && !nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64DarwinI128EvenPair) {
                    next_int
                } else {
                    next_int.next_multiple_of(2)
                };
                if aligned + 2 <= INT_ARG_REGS {
                    next_int = aligned + 2;
                    ArgLoc::IntPair(aligned, aligned + 1)
                } else {
                    next_int = INT_ARG_REGS;
                    stack = stack.next_multiple_of(16);
                    let offset = stack;
                    stack += 16;
                    ArgLoc::StackPair { offset }
                }
            }
            _ => {
                if next_int < INT_ARG_REGS {
                    let reg = next_int;
                    next_int += 1;
                    ArgLoc::Int(reg)
                } else {
                    ArgLoc::Stack {
                        offset: stack_slot(abi, &mut stack, param.ty),
                    }
                }
            }
        };
        locs.push(loc);
    }
    Ok(stack.next_multiple_of(STACK_ALIGN_BYTES))
}

fn classify_preserve_none_params(abi: Abi, params: &[AbiParam], variadic: Option<u32>, locs: &mut Vec<ArgLoc>) -> Lowered<u32> {
    if variadic.is_some() {
        return unsupported("variadic preserve_none call");
    }
    let int_regs = if nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64PreserveNoneOrder) {
        let mut swapped = PRESERVE_NONE_INT_REGS;
        swapped.swap(0, 1);
        swapped
    } else {
        PRESERVE_NONE_INT_REGS
    };
    locs.clear();
    let mut used_int = 0u32;
    let mut next_float = 0u8;
    let mut stack = 0u32;
    for param in params {
        if let ParamKind::ByVal { size, align } = param.kind {
            if align > FRAME_ALIGN_MAX_BYTES {
                return unsupported(format!("byval aligned to {align} bytes"));
            }
            let align = align.max(8);
            stack = stack.next_multiple_of(align);
            let offset = stack;
            stack += size.next_multiple_of(8);
            locs.push(ArgLoc::ByVal { offset, size });
            continue;
        }
        if param.kind == ParamKind::Sret {
            assert!(param.ty == Type::Ptr || param.ty == Type::I64);
            let loc = if let Some(reg) = take_first_free(&int_regs, &mut used_int) {
                ArgLoc::Int(reg)
            } else {
                ArgLoc::Stack {
                    offset: stack_slot(abi, &mut stack, param.ty),
                }
            };
            locs.push(loc);
            continue;
        }
        if param.kind == ParamKind::Vector && param.ty != Type::I64 {
            return unsupported(format!("vector argument of type {}", param.ty));
        }
        let float_class = param.kind == ParamKind::Vector || matches!(param.ty, Type::F32 | Type::F64 | Type::V128);
        let loc = match param.ty {
            _ if float_class => {
                if next_float < FLOAT_ARG_REGS {
                    let reg = next_float;
                    next_float += 1;
                    ArgLoc::Float(reg)
                } else {
                    ArgLoc::Stack {
                        offset: stack_slot(abi, &mut stack, param.ty),
                    }
                }
            }
            Type::I128 => {
                if let Some(lo) = take_first_free(&int_regs, &mut used_int) {
                    if let Some(hi) = take_first_free(&int_regs, &mut used_int) {
                        ArgLoc::IntPair(lo, hi)
                    } else {
                        stack = stack.next_multiple_of(8);
                        let offset = stack;
                        stack += 8;
                        ArgLoc::IntAndStack { reg: lo, offset }
                    }
                } else {
                    stack = stack.next_multiple_of(16);
                    let offset = stack;
                    stack += 16;
                    ArgLoc::StackPair { offset }
                }
            }
            Type::I8 | Type::I16 => {
                if let Some(reg) = take_first_free(&PRESERVE_NONE_NARROW_INT_REGS, &mut used_int) {
                    ArgLoc::Int(reg)
                } else {
                    ArgLoc::Stack {
                        offset: stack_slot(abi, &mut stack, param.ty),
                    }
                }
            }
            _ => {
                if let Some(reg) = take_first_free(&int_regs, &mut used_int) {
                    ArgLoc::Int(reg)
                } else {
                    ArgLoc::Stack {
                        offset: stack_slot(abi, &mut stack, param.ty),
                    }
                }
            }
        };
        locs.push(loc);
    }
    Ok(stack.next_multiple_of(STACK_ALIGN_BYTES))
}

pub fn classify_returns(returns: &[AbiParam], locs: &mut Vec<ArgLoc>) -> Lowered<()> {
    classify_returns_for(Abi::Aapcs64, returns, locs)
}

pub fn classify_returns_for(abi: Abi, returns: &[AbiParam], locs: &mut Vec<ArgLoc>) -> Lowered<()> {
    locs.clear();
    let mut next_int = 0u8;
    let mut next_float = 0u8;
    for ret in returns {
        if ret.kind == ParamKind::Vector && ret.ty != Type::I64 {
            return unsupported(format!("vector return of type {}", ret.ty));
        }
        let float_class = ret.kind == ParamKind::Vector || matches!(ret.ty, Type::F32 | Type::F64 | Type::V128);
        let loc = match ret.ty {
            _ if float_class => {
                if next_float >= FLOAT_ARG_REGS {
                    return unsupported("too many floating-point return values");
                }
                let reg = next_float;
                next_float += 1;
                ArgLoc::Float(reg)
            }
            Type::I128 => {
                let aligned = if abi == Abi::Darwin {
                    next_int
                } else {
                    next_int.next_multiple_of(2)
                };
                if aligned + 2 > INT_ARG_REGS {
                    return unsupported("too many 128-bit return values");
                }
                next_int = aligned + 2;
                ArgLoc::IntPair(aligned, aligned + 1)
            }
            _ => {
                if next_int >= INT_ARG_REGS {
                    return unsupported("too many integer return values");
                }
                let reg = next_int;
                next_int += 1;
                ArgLoc::Int(reg)
            }
        };
        locs.push(loc);
    }
    Ok(())
}
