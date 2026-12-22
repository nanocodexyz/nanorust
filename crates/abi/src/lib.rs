pub mod aarch64;
pub mod x86_64;

pub const FRAME_ALIGN_MAX_BYTES: u32 = 1 << 20;
pub const STACK_ALIGN_BYTES: u32 = 16;

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Unsupported {
    pub what: String,
}

pub type Lowered<T> = Result<T, Unsupported>;

pub fn unsupported<T>(what: impl Into<String>) -> Lowered<T> {
    Err(Unsupported { what: what.into() })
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
