pub const LIMBS: usize = 4;

pub const BITS: u64 = 256;

#[nanorust::kernel = "u256.add"]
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

#[nanorust::kernel = "u256.sub"]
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

#[nanorust::kernel = "u256.mul"]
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

#[nanorust::kernel = "u256.lt"]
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

#[nanorust::kernel = "u256.eq"]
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

#[nanorust::kernel = "u256.is_zero"]
#[inline]
pub const fn is_zero(a: [u64; LIMBS]) -> bool {
    eq(a, [0; LIMBS])
}

#[nanorust::kernel = "u256.shl"]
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

#[nanorust::kernel = "u256.shr"]
#[inline]
pub const fn shr(a: [u64; LIMBS], shift: u64) -> [u64; LIMBS] {
    shift_right(a, shift, 0)
}

#[nanorust::kernel = "u256.sar"]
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

#[nanorust::kernel = "u256.div_rem"]
#[inline]
pub const fn div_rem(a: [u64; LIMBS], b: [u64; LIMBS]) -> [u64; 2 * LIMBS] {
    let mut out = [0u64; 2 * LIMBS];
    if is_zero(b) {
        return out;
    }
    if lt(a, b) {
        let mut index = 0;
        while index < LIMBS {
            out[LIMBS + index] = a[index];
            index += 1;
        }
        return out;
    }
    let divisor = significant(b);
    let dividend = significant(a);
    if dividend == 1 {
        out[0] = a[0] / b[0];
        out[LIMBS] = a[0] % b[0];
        return out;
    }
    if is_power_of_two(b, divisor) {
        let shift = trailing_zeros(b);
        let quotient = shr(a, shift);
        let mask = sub(b, [1, 0, 0, 0]);
        let mut index = 0;
        while index < LIMBS {
            out[index] = quotient[index];
            out[LIMBS + index] = a[index] & mask[index];
            index += 1;
        }
        return out;
    }
    let shift = b[divisor - 1].leading_zeros();
    let d = shl(b, shift as u64);
    let mut u = [0u64; LIMBS + 1];
    let shifted = shl(a, shift as u64);
    let mut index = 0;
    while index < LIMBS {
        u[index] = shifted[index];
        index += 1;
    }
    u[LIMBS] = spill(a[LIMBS - 1], shift);
    if divisor == 1 {
        let v = reciprocal(d[0]);
        let mut remainder = u[dividend];
        let mut index = dividend;
        while index > 0 {
            index -= 1;
            let (q, r) = div_2x1(remainder, u[index], d[0], v);
            out[index] = q;
            remainder = r;
        }
        out[LIMBS] = remainder >> shift;
        return out;
    }
    let high = d[divisor - 1];
    let low = d[divisor - 2];
    let v = reciprocal_2(high, low);
    let mut j = dividend - divisor + 1;
    while j > 0 {
        j -= 1;
        let top = u[j + divisor];
        let next = u[j + divisor - 1];
        if top == high && next == low {
            let mut borrow = 0;
            let mut index = 0;
            while index < divisor {
                let (limb, carry) = sub_mul(u[j + index], u64::MAX, d[index], borrow);
                u[j + index] = limb;
                borrow = carry;
                index += 1;
            }
            u[j + divisor] = 0;
            out[j] = u64::MAX;
            continue;
        }
        let (mut q, r1, r0) = div_3x2(top, next, u[j + divisor - 2], high, low, v);
        let mut borrow = 0;
        let mut index = 0;
        while index + 2 < divisor {
            let (limb, carry) = sub_mul(u[j + index], q, d[index], borrow);
            u[j + index] = limb;
            borrow = carry;
            index += 1;
        }
        let (r0, first) = r0.overflowing_sub(borrow);
        let (r1, second) = r1.overflowing_sub(first as u64);
        u[j + divisor - 2] = r0;
        u[j + divisor - 1] = r1;
        u[j + divisor] = 0;
        if second {
            q = q.wrapping_sub(1);
            let mut carry = false;
            let mut index = 0;
            while index < divisor {
                let (sum, first) = u[j + index].overflowing_add(d[index]);
                let (sum, second) = sum.overflowing_add(carry as u64);
                u[j + index] = sum;
                carry = first | second;
                index += 1;
            }
        }
        out[j] = q;
    }
    let mut index = 0;
    while index < divisor {
        let above = if index + 1 < divisor { u[index + 1] } else { 0 };
        out[LIMBS + index] = funnel_right(u[index], above, shift);
        index += 1;
    }
    out
}

#[nanorust::kernel = "u256.addmod"]
#[inline]
pub const fn addmod(a: [u64; LIMBS], b: [u64; LIMBS], m: [u64; LIMBS]) -> [u64; LIMBS] {
    if is_zero(m) {
        return [0; LIMBS];
    }
    if lt(a, m) && lt(b, m) {
        return add_mod_reduced(a, b, m);
    }
    let ra = remainder_of(a, m);
    let rb = remainder_of(b, m);
    add_mod_reduced(ra, rb, m)
}

#[nanorust::kernel = "u256.mulmod"]
#[inline]
pub const fn mulmod(a: [u64; LIMBS], b: [u64; LIMBS], m: [u64; LIMBS]) -> [u64; LIMBS] {
    if is_zero(m) {
        return [0; LIMBS];
    }
    let mut x = remainder_of(a, m);
    let y = remainder_of(b, m);
    let mut acc = [0; LIMBS];
    let mut i = 0;
    while i < BITS as usize {
        if (y[i / 64] >> (i % 64)) & 1 != 0 {
            acc = add_mod_reduced(acc, x, m);
        }
        x = add_mod_reduced(x, x, m);
        i += 1;
    }
    acc
}

#[nanorust::kernel = "u256.exp"]
#[inline]
pub const fn exp(base: [u64; LIMBS], exponent: [u64; LIMBS]) -> [u64; LIMBS] {
    let mut result = [1, 0, 0, 0];
    let mut b = base;
    let mut e = exponent;
    while !is_zero(e) {
        if e[0] & 1 != 0 {
            result = mul(result, b);
        }
        b = mul(b, b);
        e = shr(e, 1);
    }
    result
}

#[inline]
const fn remainder_of(a: [u64; LIMBS], m: [u64; LIMBS]) -> [u64; LIMBS] {
    let out = div_rem(a, m);
    [out[4], out[5], out[6], out[7]]
}

#[inline]
const fn add_mod_reduced(a: [u64; LIMBS], b: [u64; LIMBS], m: [u64; LIMBS]) -> [u64; LIMBS] {
    let mut sum = [0u64; LIMBS];
    let mut carry = false;
    let mut index = 0;
    while index < LIMBS {
        let (value, first) = a[index].overflowing_add(b[index]);
        let (value, second) = value.overflowing_add(carry as u64);
        sum[index] = value;
        carry = first | second;
        index += 1;
    }
    if carry || !lt(sum, m) { sub(sum, m) } else { sum }
}

#[inline]
const fn significant(a: [u64; LIMBS]) -> usize {
    let mut count = LIMBS;
    while count > 1 && a[count - 1] == 0 {
        count -= 1;
    }
    count
}

#[inline]
const fn is_power_of_two(a: [u64; LIMBS], count: usize) -> bool {
    if a[count - 1] & a[count - 1].wrapping_sub(1) != 0 {
        return false;
    }
    let mut index = 0;
    while index + 1 < count {
        if a[index] != 0 {
            return false;
        }
        index += 1;
    }
    true
}

#[inline]
const fn trailing_zeros(a: [u64; LIMBS]) -> u64 {
    let mut index = 0;
    while index + 1 < LIMBS && a[index] == 0 {
        index += 1;
    }
    index as u64 * 64 + a[index].trailing_zeros() as u64
}

#[inline]
const fn spill(word: u64, shift: u32) -> u64 {
    if shift == 0 { 0 } else { word >> (64 - shift) }
}

#[inline]
const fn funnel_right(low: u64, high: u64, shift: u32) -> u64 {
    if shift == 0 { low } else { (low >> shift) | (high << (64 - shift)) }
}

#[inline]
const fn mul_wide(a: u64, b: u64) -> (u64, u64) {
    let wide = a as u128 * b as u128;
    (wide as u64, (wide >> 64) as u64)
}

#[inline]
const fn sub_mul(limb: u64, q: u64, d: u64, borrow: u64) -> (u64, u64) {
    let (low, high) = mul_wide(q, d);
    let (low, carry) = low.overflowing_add(borrow);
    let high = high + carry as u64;
    let (limb, under) = limb.overflowing_sub(low);
    (limb, high + under as u64)
}

const HALF: u32 = 32;

const HALF_MASK: u64 = u32::MAX as u64;

#[inline]
const fn div_half(high: u64, digit: u64, divisor: u64) -> u64 {
    let top = divisor >> HALF;
    let bottom = divisor & HALF_MASK;
    let mut q = high / top;
    let mut rest = high - q * top;
    while q > HALF_MASK || q * bottom > (rest << HALF | digit) {
        q -= 1;
        rest += top;
        if rest > HALF_MASK {
            break;
        }
    }
    q
}

#[inline]
const fn reciprocal(d: u64) -> u64 {
    let high = !d;
    let q1 = div_half(high, HALF_MASK, d);
    let middle = (high << HALF | HALF_MASK).wrapping_sub(q1.wrapping_mul(d));
    let q0 = div_half(middle, HALF_MASK, d);
    q1 << HALF | q0
}

#[inline]
const fn reciprocal_2(high: u64, low: u64) -> u64 {
    let mut v = reciprocal(high);
    let (mut p, overflow) = high.wrapping_mul(v).overflowing_add(low);
    if overflow {
        v = v.wrapping_sub(1);
        if p >= high {
            v = v.wrapping_sub(1);
            p = p.wrapping_sub(high);
        }
        p = p.wrapping_sub(high);
    }
    let (t0, t1) = mul_wide(v, low);
    let (p, overflow) = p.overflowing_add(t1);
    if overflow {
        v = v.wrapping_sub(1);
        if p > high || (p == high && t0 >= low) {
            v = v.wrapping_sub(1);
        }
    }
    v
}

#[inline]
const fn div_2x1(high: u64, low: u64, d: u64, v: u64) -> (u64, u64) {
    let (q0, q1) = mul_wide(high, v);
    let (q0, carry) = q0.overflowing_add(low);
    let mut q = q1.wrapping_add(high).wrapping_add(carry as u64).wrapping_add(1);
    let mut r = low.wrapping_sub(q.wrapping_mul(d));
    if r > q0 {
        q = q.wrapping_sub(1);
        r = r.wrapping_add(d);
    }
    if r >= d {
        q += 1;
        r -= d;
    }
    (q, r)
}

#[inline]
const fn div_3x2(u2: u64, u1: u64, u0: u64, high: u64, low: u64, v: u64) -> (u64, u64, u64) {
    let (q0, q1) = mul_wide(u2, v);
    let (q0, carry) = q0.overflowing_add(u1);
    let q1 = q1.wrapping_add(u2).wrapping_add(carry as u64);
    let r1 = u1.wrapping_sub(q1.wrapping_mul(high));
    let (t0, t1) = mul_wide(low, q1);
    let (r0, first) = u0.overflowing_sub(t0);
    let r1 = r1.wrapping_sub(t1).wrapping_sub(first as u64);
    let (mut r0, second) = r0.overflowing_sub(low);
    let mut r1 = r1.wrapping_sub(high).wrapping_sub(second as u64);
    let mut q = q1.wrapping_add(1);
    if r1 >= q0 {
        q = q.wrapping_sub(1);
        let (sum, carry) = r0.overflowing_add(low);
        r0 = sum;
        r1 = r1.wrapping_add(high).wrapping_add(carry as u64);
    }
    if r1 > high || (r1 == high && r0 >= low) {
        q += 1;
        let (difference, borrow) = r0.overflowing_sub(low);
        r0 = difference;
        r1 = r1.wrapping_sub(high).wrapping_sub(borrow as u64);
    }
    (q, r1, r0)
}
