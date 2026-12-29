#![no_std]
use nanorust_kernels::u256;

#[no_mangle]
pub extern "C" fn addmod_words(out: &mut [u64; 4], a: &[u64; 4], b: &[u64; 4], m: &[u64; 4]) {
    *out = u256::addmod(*a, *b, *m);
}
