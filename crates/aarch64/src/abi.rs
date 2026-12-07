use crate::lower::{Lowered, unsupported};
use nanorust_ir::{AbiParam, ParamKind, Type};

pub const INT_ARG_REGS: u8 = 8;
pub const FLOAT_ARG_REGS: u8 = 8;
pub const INDIRECT_RESULT_REG: u8 = 8;
pub const STACK_ALIGN_BYTES: u32 = 16;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Abi {
    Aapcs64,
    Darwin,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ArgLoc {
    Int(u8),
    IntPair(u8, u8),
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

pub fn classify_params(abi: Abi, params: &[AbiParam], variadic: Option<u32>, locs: &mut Vec<ArgLoc>) -> Lowered<u32> {
    let mut next_int = 0u8;
    let mut next_float = 0u8;
    let mut stack = 0u32;
    locs.clear();
    for (index, param) in params.iter().enumerate() {
        let anonymous = variadic.is_some_and(|fixed| index as u32 >= fixed);
        if anonymous && abi == Abi::Darwin {
            let align = if param.ty.bytes() == 16 { 16 } else { 8 };
            stack = stack.next_multiple_of(align);
            let offset = stack;
            stack += align.max(param.ty.bytes().next_multiple_of(8));
            locs.push(if param.ty == Type::I128 {
                ArgLoc::StackPair { offset }
            } else {
                ArgLoc::Stack { offset }
            });
            continue;
        }
        if let ParamKind::ByVal { size, align } = param.kind {
            if align > crate::lower::SLOT_ALIGN_MAX_BYTES {
                return unsupported(format!("byval parameter aligned to {align} bytes"));
            }
            stack = stack.next_multiple_of(align.max(8));
            locs.push(ArgLoc::ByVal { offset: stack, size });
            stack += size.next_multiple_of(8);
            continue;
        }
        if param.kind == ParamKind::Sret {
            if param.ty != Type::Ptr && param.ty != Type::I64 {
                return unsupported("sret parameter that is not a pointer");
            }
            locs.push(ArgLoc::Int(INDIRECT_RESULT_REG));
            continue;
        }
        if param.kind == ParamKind::Vector && param.ty != Type::I64 {
            return unsupported(format!("{}-byte vector parameter outside v128", param.ty.bytes()));
        }
        let vector_bits = param.kind == ParamKind::Vector;
        let float_class = vector_bits || matches!(param.ty, Type::F32 | Type::F64 | Type::V128);
        let loc = match param.ty {
            _ if float_class => {
                if next_float < FLOAT_ARG_REGS {
                    next_float += 1;
                    ArgLoc::Float(next_float - 1)
                } else {
                    ArgLoc::Stack {
                        offset: stack_slot(abi, &mut stack, param.ty),
                    }
                }
            }
            Type::I128 => {
                let aligned = next_int.next_multiple_of(2);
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
                    next_int += 1;
                    ArgLoc::Int(next_int - 1)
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
    let mut next_int = 0u8;
    let mut next_float = 0u8;
    locs.clear();
    for ret in returns {
        if ret.kind == ParamKind::Vector && ret.ty != Type::I64 {
            return unsupported(format!("{}-byte vector return outside v128", ret.ty.bytes()));
        }
        let vector_bits = ret.kind == ParamKind::Vector;
        let loc = match ret.ty {
            _ if vector_bits => {
                if next_float >= FLOAT_ARG_REGS {
                    return unsupported("more than eight float return values");
                }
                next_float += 1;
                ArgLoc::Float(next_float - 1)
            }
            Type::F32 | Type::F64 | Type::V128 => {
                if next_float >= FLOAT_ARG_REGS {
                    return unsupported("more than eight float return values");
                }
                next_float += 1;
                ArgLoc::Float(next_float - 1)
            }
            Type::I128 => {
                let aligned = next_int.next_multiple_of(2);
                if aligned + 2 > INT_ARG_REGS {
                    return unsupported("too many 128-bit return values");
                }
                next_int = aligned + 2;
                ArgLoc::IntPair(aligned, aligned + 1)
            }
            _ => {
                if next_int >= INT_ARG_REGS {
                    return unsupported("more than eight integer return values");
                }
                next_int += 1;
                ArgLoc::Int(next_int - 1)
            }
        };
        locs.push(loc);
    }
    Ok(())
}
