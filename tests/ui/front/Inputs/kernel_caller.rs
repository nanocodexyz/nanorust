#![no_std]
use nanorust_kernels::u256;

#[no_mangle]
pub extern "C" fn add_words(out: &mut [u64; 4], a: &[u64; 4], b: &[u64; 4]) {
    *out = u256::add(*a, *b);
}

#[no_mangle]
pub extern "C" fn addmod_words(out: &mut [u64; 4], a: &[u64; 4], b: &[u64; 4], m: &[u64; 4]) {
    *out = u256::addmod(*a, *b, *m);
}

#[no_mangle]
pub extern "C" fn mulmod_words(out: &mut [u64; 4], a: &[u64; 4], b: &[u64; 4], m: &[u64; 4]) {
    *out = u256::mulmod(*a, *b, *m);
}

#[no_mangle]
pub extern "C" fn exp_words(out: &mut [u64; 4], base: &[u64; 4], exp: &[u64; 4]) {
    *out = u256::exp(*base, *exp);
}

#[no_mangle]
pub extern "C" fn div_words(out: &mut [u64; 8], a: &[u64; 4], b: &[u64; 4]) {
    *out = u256::div_rem(*a, *b);
}

#[no_mangle]
pub extern "C" fn eq_words(a: &[u64; 4], b: &[u64; 4]) -> bool {
    u256::eq(*a, *b)
}
