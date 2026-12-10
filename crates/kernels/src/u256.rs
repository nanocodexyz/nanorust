pub const LIMBS: usize = 4;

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
