#![no_std]

#[no_mangle]
pub extern "C" fn add_words(out: &mut [u64; 4], a: &[u64; 4], b: &[u64; 4]) {
    *out = nanorust_kernels::u256::add(*a, *b);
}
