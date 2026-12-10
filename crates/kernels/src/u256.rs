pub const LIMBS: usize = 4;

pub const BITS: u64 = 256;

#[inline]
pub const fn add(a: [u64; LIMBS], b: [u64; LIMBS]) -> [u64; LIMBS] {
    let mut out = [0u64; LIMBS];
    let mut carry = false;
    let mut index = 0;
    while index < LIMBS {
        let (sum, first) = a[index].overflowing_add(b[index]);
        let (sum, second) = sum.overflowing_add(carry as u64);
        out[index] = sum;
        carry = first | second;
        index += 1;
    }
    out
}

#[inline]
pub const fn sub(a: [u64; LIMBS], b: [u64; LIMBS]) -> [u64; LIMBS] {
    let mut out = [0u64; LIMBS];
    let mut borrow = false;
    let mut index = 0;
    while index < LIMBS {
        let (difference, first) = a[index].overflowing_sub(b[index]);
        let (difference, second) = difference.overflowing_sub(borrow as u64);
        out[index] = difference;
        borrow = first | second;
        index += 1;
    }
    out
}

#[inline]
pub const fn mul(a: [u64; LIMBS], b: [u64; LIMBS]) -> [u64; LIMBS] {
    let mut out = [0u64; LIMBS];
    let mut row = 0;
    while row < LIMBS {
        let mut carry = 0u64;
        let mut column = 0;
        while row + column < LIMBS {
            let wide = a[row] as u128 * b[column] as u128 + out[row + column] as u128 + carry as u128;
            out[row + column] = wide as u64;
            carry = (wide >> 64) as u64;
            column += 1;
        }
        row += 1;
    }
    out
}

#[inline]
pub const fn lt(a: [u64; LIMBS], b: [u64; LIMBS]) -> bool {
    let mut index = LIMBS;
    while index > 0 {
        index -= 1;
        if a[index] != b[index] {
            return a[index] < b[index];
        }
    }
    false
}

#[inline]
pub const fn eq(a: [u64; LIMBS], b: [u64; LIMBS]) -> bool {
    let mut index = 0;
    while index < LIMBS {
        if a[index] != b[index] {
            return false;
        }
        index += 1;
    }
    true
}

#[inline]
pub const fn is_zero(a: [u64; LIMBS]) -> bool {
    eq(a, [0; LIMBS])
}

#[inline]
pub const fn shl(a: [u64; LIMBS], shift: u64) -> [u64; LIMBS] {
    let mut out = [0u64; LIMBS];
    if shift >= BITS {
        return out;
    }
    let words = (shift / 64) as usize;
    let bits = (shift % 64) as u32;
    let mut index = words;
    while index < LIMBS {
        let source = index - words;
        let mut word = a[source] << bits;
        if bits != 0 && source > 0 {
            word |= a[source - 1] >> (64 - bits);
        }
        out[index] = word;
        index += 1;
    }
    out
}

#[inline]
pub const fn shr(a: [u64; LIMBS], shift: u64) -> [u64; LIMBS] {
    shift_right(a, shift, 0)
}

#[inline]
pub const fn sar(a: [u64; LIMBS], shift: u64) -> [u64; LIMBS] {
    let fill = if a[LIMBS - 1] >> 63 == 1 { u64::MAX } else { 0 };
    shift_right(a, shift, fill)
}

#[inline]
const fn shift_right(a: [u64; LIMBS], shift: u64, fill: u64) -> [u64; LIMBS] {
    let mut out = [fill; LIMBS];
    if shift >= BITS {
        return out;
    }
    let words = (shift / 64) as usize;
    let bits = (shift % 64) as u32;
    let mut index = 0;
    while index < LIMBS {
        let source = index + words;
        let low = if source < LIMBS { a[source] } else { fill };
        let high = if source + 1 < LIMBS { a[source + 1] } else { fill };
        let mut word = low >> bits;
        if bits != 0 {
            word |= high << (64 - bits);
        }
        out[index] = word;
        index += 1;
    }
    out
}
