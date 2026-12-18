#![no_std]
#![feature(register_tool)]
#![register_tool(nanorust)]

pub mod u256 {
    #[nanorust::kernel = "u256.add"]
    #[inline(never)]
    pub fn add(_: [u64; 4], _: [u64; 4]) -> [u64; 4] {
        [99; 4]
    }

    #[inline(never)]
    pub fn sub(_: [u64; 4], _: [u64; 4]) -> [u64; 4] {
        [77; 4]
    }
}
