use crate::emit::Emit;
use nanorust_ir::{Block, FunctionBuilder, IntCC, Kernel, Type, Value, Variable};
use nanorust_sim_core::{Canary, armed};

const LIMBS: usize = 4;

const SEED_NUMERATOR: u64 = (1 << 19) - 3 * (1 << 8);

type Limbs = [Value; LIMBS];

pub fn div_rem(builder: &mut FunctionBuilder) {
    let mut e = Emit { b: builder };
    let entry = e.b.entry_block();
    let params = e.b.block_params(entry).to_vec();
    let a = limbs(&params[..LIMBS]);
    let d = limbs(&params[LIMBS..]);
    let done = e.b.create_block();
    let outputs: Vec<Value> = (0..2 * LIMBS).map(|_| e.b.append_block_param(done, Type::I64)).collect();
    let zero = e.word(0);
    let one = e.word(1);

    let by_zero = e.b.create_block();
    let nonzero = e.b.create_block();
    let divisor_zero = e.kernel(Kernel::U256IsZero, &d)[0];
    e.b.brif(divisor_zero, by_zero, &[], nonzero, &[]);
    e.b.set_cold(by_zero);
    e.b.switch_to_block(by_zero);
    e.b.jump(done, &[zero; 2 * LIMBS]);

    e.b.switch_to_block(nonzero);
    let smaller = e.b.create_block();
    let at_least = e.b.create_block();
    let less = e.kernel(Kernel::U256Lt, &[a, d].concat())[0];
    e.b.brif(less, smaller, &[], at_least, &[]);
    e.b.switch_to_block(smaller);
    e.b.jump(done, &[zero, zero, zero, zero, a[0], a[1], a[2], a[3]]);

    e.b.switch_to_block(at_least);
    let mask = limbs(&e.kernel(Kernel::U256Sub, &[d, [one, zero, zero, zero]].concat()));
    let mut overlap = e.and(d[0], mask[0]);
    for index in 1..LIMBS {
        let part = e.and(d[index], mask[index]);
        overlap = e.or(overlap, part);
    }
    let power = e.b.create_block();
    let general = e.b.create_block();
    let single_bit = e.cmp(IntCC::Eq, overlap, zero);
    e.b.brif(single_bit, power, &[], general, &[]);

    e.b.switch_to_block(power);
    let shift = trailing_zeros(&mut e, d);
    let quotient = e.kernel(Kernel::U256Shr, &[a[0], a[1], a[2], a[3], shift]);
    let mut args = quotient;
    let kept_mask = if armed(Canary::KernelDivPowerMaskKeepsBit) { d } else { mask };
    for index in 0..LIMBS {
        let kept = e.and(a[index], kept_mask[index]);
        args.push(kept);
    }
    e.b.jump(done, &args);

    e.b.switch_to_block(general);
    let upper = e.or(d[1], d[2]);
    let upper = e.or(upper, d[3]);
    let wide_divisor = e.is_nonzero(upper);
    let wide = e.b.create_block();
    let narrow = e.b.create_block();
    e.b.brif(wide_divisor, wide, &[], narrow, &[]);

    e.b.switch_to_block(narrow);
    let upper = e.or(a[1], a[2]);
    let upper = e.or(upper, a[3]);
    let wide_dividend = e.is_nonzero(upper);
    let by_word = e.b.create_block();
    let single = e.b.create_block();
    e.b.brif(wide_dividend, by_word, &[], single, &[]);

    e.b.switch_to_block(single);
    let q = e.udiv(a[0], d[0]);
    let product = e.mul(q, d[0]);
    let r = e.sub(a[0], product);
    e.b.jump(done, &[q, zero, zero, zero, r, zero, zero, zero]);

    e.b.switch_to_block(by_word);
    div_by_word(&mut e, a, d[0], done);

    e.b.switch_to_block(wide);
    let four = e.b.create_block();
    let below_four = e.b.create_block();
    let top = e.is_nonzero(d[3]);
    e.b.brif(top, four, &[], below_four, &[]);
    e.b.switch_to_block(below_four);
    let three = e.b.create_block();
    let two = e.b.create_block();
    let top = e.is_nonzero(d[2]);
    e.b.brif(top, three, &[], two, &[]);
    for (block, count) in [(four, 4), (three, 3), (two, 2)] {
        e.b.switch_to_block(block);
        knuth(&mut e, a, d, count, done);
    }

    e.b.switch_to_block(done);
    e.b.ret(&outputs);
}

fn limbs(values: &[Value]) -> Limbs {
    values.try_into().expect("a 256-bit value has four limbs")
}

fn trailing_zeros(e: &mut Emit, d: Limbs) -> Value {
    let mut count = e.ctz(d[LIMBS - 1]);
    let offset = e.word(64 * (LIMBS as u64 - 1));
    count = e.add(count, offset);
    for index in (0..LIMBS - 1).rev() {
        let here = e.ctz(d[index]);
        let offset = e.word(64 * index as u64);
        let here = e.add(here, offset);
        let present = e.is_nonzero(d[index]);
        count = e.select(present, here, count);
    }
    count
}

fn shift_left_small(e: &mut Emit, a: Limbs, shift: Value) -> [Value; LIMBS + 1] {
    let sixty_three = e.word(63);
    let rest = e.sub(sixty_three, shift);
    let mut out = [a[0]; LIMBS + 1];
    out[0] = e.shl(a[0], shift);
    for index in 1..LIMBS {
        let high = e.shl(a[index], shift);
        let half = e.shr_by(a[index - 1], 1);
        let low = e.shr(half, rest);
        out[index] = e.or(high, low);
    }
    let half = e.shr_by(a[LIMBS - 1], 1);
    out[LIMBS] = e.shr(half, rest);
    out
}

fn shift_right_small(e: &mut Emit, u: Limbs, shift: Value) -> Limbs {
    let sixty_three = e.word(63);
    let rest = e.sub(sixty_three, shift);
    let mut out = u;
    for index in 0..LIMBS - 1 {
        let low = e.shr(u[index], shift);
        let doubled = e.shl_by(u[index + 1], 1);
        let high = e.shl(doubled, rest);
        out[index] = e.or(low, high);
    }
    out[LIMBS - 1] = e.shr(u[LIMBS - 1], shift);
    out
}

fn div_by_word(e: &mut Emit, a: Limbs, divisor: Value, done: Block) {
    let zero = e.word(0);
    let shift = e.clz(divisor);
    let d = e.shl(divisor, shift);
    let v = reciprocal(e, d);
    let u = shift_left_small(e, a, shift);
    let remainder = e.b.declare_var(Type::I64);
    let quotient: Vec<Variable> = (0..LIMBS).map(|_| e.b.declare_var(Type::I64)).collect();
    let steps: Vec<Block> = (0..LIMBS).map(|_| e.b.create_block()).collect();
    let finish = e.b.create_block();
    let starts: Vec<Block> = (1..LIMBS).map(|_| e.b.create_block()).collect();

    let three_limbs = e.b.create_block();
    let top = e.is_nonzero(a[3]);
    e.b.brif(top, starts[2], &[], three_limbs, &[]);
    e.b.switch_to_block(three_limbs);
    let top = e.is_nonzero(a[2]);
    e.b.brif(top, starts[1], &[], starts[0], &[]);
    for first in 1..LIMBS {
        e.b.switch_to_block(starts[first - 1]);
        e.b.def_var(remainder, u[first + 1]);
        for skipped in &quotient[first + 1..] {
            e.b.def_var(*skipped, zero);
        }
        e.b.jump(steps[first], &[]);
    }

    for index in (0..LIMBS).rev() {
        e.b.switch_to_block(steps[index]);
        let high = e.b.use_var(remainder);
        let (q, r) = div_2x1(e, high, u[index], d, v);
        e.b.def_var(quotient[index], q);
        e.b.def_var(remainder, r);
        let next = if index == 0 { finish } else { steps[index - 1] };
        e.b.jump(next, &[]);
    }

    e.b.switch_to_block(finish);
    let mut args: Vec<Value> = quotient.iter().map(|var| e.b.use_var(*var)).collect();
    let r = e.b.use_var(remainder);
    let r = if armed(Canary::KernelDivWordRemainderUnshifted) {
        r
    } else {
        e.shr(r, shift)
    };
    args.extend([r, zero, zero, zero]);
    e.b.jump(done, &args);
}

fn knuth(e: &mut Emit, a: Limbs, divisor: Limbs, count: usize, done: Block) {
    let zero = e.word(0);
    let max = e.word(u64::MAX);
    let shift = e.clz(divisor[count - 1]);
    let d = shift_left_small(e, divisor, shift);
    let u = shift_left_small(e, a, shift);
    let high = d[count - 1];
    let low = d[count - 2];
    let v = reciprocal_2(e, high, low);
    let digits = LIMBS - count + 1;
    let limb_vars: Vec<Variable> = (0..=LIMBS).map(|_| e.b.declare_var(Type::I64)).collect();
    let quotient: Vec<Variable> = (0..LIMBS).map(|_| e.b.declare_var(Type::I64)).collect();
    let steps: Vec<Block> = (0..digits).map(|_| e.b.create_block()).collect();
    let starts: Vec<Block> = (0..digits).map(|_| e.b.create_block()).collect();
    let finish = e.b.create_block();

    for first in (1..digits).rev() {
        let lower = e.b.create_block();
        let top = e.is_nonzero(a[first + count - 1]);
        e.b.brif(top, starts[first], &[], lower, &[]);
        e.b.switch_to_block(lower);
    }
    e.b.jump(starts[0], &[]);
    for first in 0..digits {
        e.b.switch_to_block(starts[first]);
        for (var, value) in limb_vars.iter().zip(u) {
            e.b.def_var(*var, value);
        }
        for skipped in &quotient[first + 1..] {
            e.b.def_var(*skipped, zero);
        }
        e.b.jump(steps[first], &[]);
    }

    for j in (0..digits).rev() {
        let next = if j == 0 { finish } else { steps[j - 1] };
        e.b.switch_to_block(steps[j]);
        let top = e.b.use_var(limb_vars[j + count]);
        let second = e.b.use_var(limb_vars[j + count - 1]);
        let third = e.b.use_var(limb_vars[j + count - 2]);
        if count > 2 {
            let top_equal = e.cmp(IntCC::Eq, top, high);
            let second_equal = e.cmp(IntCC::Eq, second, low);
            let saturated = e.both(top_equal, second_equal);
            let full = e.b.create_block();
            let estimate = e.b.create_block();
            e.b.brif(saturated, full, &[], estimate, &[]);

            e.b.set_cold(full);
            e.b.switch_to_block(full);
            let mut borrow = zero;
            for index in 0..count {
                let limb = e.b.use_var(limb_vars[j + index]);
                let (limb, carry) = sub_mul(e, limb, max, d[index], borrow);
                e.b.def_var(limb_vars[j + index], limb);
                borrow = carry;
            }
            e.b.def_var(limb_vars[j + count], zero);
            let digit = if armed(Canary::KernelDivSaturatedDigitLow) {
                e.sub(max, borrow)
            } else {
                max
            };
            e.b.def_var(quotient[j], digit);
            e.b.jump(next, &[]);

            e.b.switch_to_block(estimate);
        }
        let (q, r1, r0) = div_3x2(e, top, second, third, high, low, v);
        let mut borrow = zero;
        for index in 0..count - 2 {
            let limb = e.b.use_var(limb_vars[j + index]);
            let (limb, carry) = sub_mul(e, limb, q, d[index], borrow);
            e.b.def_var(limb_vars[j + index], limb);
            borrow = carry;
        }
        let (r0, first) = e.subs(r0, borrow);
        let first = e.widen(first);
        let (r1, second) = e.subs(r1, first);
        e.b.def_var(limb_vars[j + count - 2], r0);
        e.b.def_var(limb_vars[j + count - 1], r1);
        e.b.def_var(limb_vars[j + count], zero);
        e.b.def_var(quotient[j], q);
        let add_back = e.b.create_block();
        let second = if armed(Canary::KernelDivSkipsAddBack) {
            e.cmp(IntCC::Ne, zero, zero)
        } else {
            second
        };
        e.b.brif(second, add_back, &[], next, &[]);

        e.b.set_cold(add_back);
        e.b.switch_to_block(add_back);
        let one = e.word(1);
        let q = e.sub(q, one);
        e.b.def_var(quotient[j], q);
        let mut carry = zero;
        for index in 0..count {
            let limb = e.b.use_var(limb_vars[j + index]);
            let (sum, first) = e.adds(limb, d[index]);
            let (sum, second) = e.adds(sum, carry);
            let any = e.either(first, second);
            carry = e.widen(any);
            e.b.def_var(limb_vars[j + index], sum);
        }
        e.b.jump(next, &[]);
    }

    e.b.switch_to_block(finish);
    let mut args: Vec<Value> = quotient.iter().map(|var| e.b.use_var(*var)).collect();
    let rest: Vec<Value> = limb_vars[..LIMBS].iter().map(|var| e.b.use_var(*var)).collect();
    let r = shift_right_small(e, limbs(&rest), shift);
    args.extend(r);
    e.b.jump(done, &args);
}

fn sub_mul(e: &mut Emit, limb: Value, q: Value, d: Value, borrow: Value) -> (Value, Value) {
    let (low, high) = e.mul_wide(q, d);
    let (low, carry) = e.adds(low, borrow);
    let carry = e.widen(carry);
    let high = e.add(high, carry);
    let (limb, under) = e.subs(limb, low);
    let under = e.widen(under);
    let borrow = e.add(high, under);
    (limb, borrow)
}

fn reciprocal(e: &mut Emit, d: Value) -> Value {
    let one = e.word(1);
    let low_bit = e.and(d, one);
    let d9 = e.shr_by(d, 55);
    let d40 = e.shr_by(d, 24);
    let d40 = e.add(d40, one);
    let d63 = e.add(d, one);
    let d63 = e.shr_by(d63, 1);
    let seed = e.word(SEED_NUMERATOR);
    let v0 = e.udiv(seed, d9);
    let square = e.mul(v0, v0);
    let square = e.mul(square, d40);
    let square = e.shr_by(square, 40);
    let v1 = e.shl_by(v0, 11);
    let v1 = e.sub(v1, square);
    let v1 = e.sub(v1, one);
    let scaled = e.mul(v1, d40);
    let top = e.word(1 << 60);
    let rest = e.sub(top, scaled);
    let rest = e.mul(v1, rest);
    let rest = e.shr_by(rest, 47);
    let v2 = e.shl_by(v1, 13);
    let v2 = e.add(v2, rest);
    let half = e.shr_by(v2, 1);
    let zero = e.word(0);
    let odd = e.sub(zero, low_bit);
    let half = e.and(half, odd);
    let product = e.mul(v2, d63);
    let error = e.sub(half, product);
    let correction = e.mul_high(v2, error);
    let correction = e.shr_by(correction, 1);
    let v3 = e.shl_by(v2, 31);
    let v3 = e.add(v3, correction);
    let (low, high) = e.mul_wide(v3, d);
    let (_, carry) = e.adds(low, d);
    let carry = e.widen(carry);
    let v4 = e.sub(v3, high);
    let v4 = e.sub(v4, carry);
    e.sub(v4, d)
}

fn reciprocal_2(e: &mut Emit, high: Value, low: Value) -> Value {
    let v = reciprocal(e, high);
    let product = e.mul(high, v);
    let (p, overflow) = e.adds(product, low);
    let reached = e.cmp(IntCC::Uge, p, high);
    let twice = e.both(overflow, reached);
    let first = e.widen(overflow);
    let second = e.widen(twice);
    let v = e.sub(v, first);
    let v = e.sub(v, second);
    let drop_one = e.when(overflow, high);
    let drop_two = e.when(twice, high);
    let p = e.sub(p, drop_one);
    let p = e.sub(p, drop_two);
    let (t0, t1) = e.mul_wide(v, low);
    let (p, overflow) = e.adds(p, t1);
    let beyond = e.wide_at_least(p, t0, high, low);
    let twice = e.both(overflow, beyond);
    let first = e.widen(overflow);
    let second = e.widen(twice);
    let v = e.sub(v, first);
    e.sub(v, second)
}

fn rarely(e: &mut Emit, flag: Value, values: &[Value], fix: impl FnOnce(&mut Emit, &[Value]) -> Vec<Value>) -> Vec<Value> {
    let fixup = e.b.create_block();
    let join = e.b.create_block();
    let params: Vec<Value> = values.iter().map(|_| e.b.append_block_param(join, Type::I64)).collect();
    e.b.brif(flag, fixup, &[], join, values);
    e.b.set_cold(fixup);
    e.b.switch_to_block(fixup);
    let fixed = fix(e, values);
    e.b.jump(join, &fixed);
    e.b.switch_to_block(join);
    params
}

fn div_2x1(e: &mut Emit, high: Value, low: Value, d: Value, v: Value) -> (Value, Value) {
    let (q0, q1) = e.mul_wide(high, v);
    let (q0, carry) = e.adds(q0, low);
    let carry = e.widen(carry);
    let q = e.add(q1, high);
    let q = e.add(q, carry);
    let one = e.word(1);
    let next = e.add(q, one);
    let product = e.mul(next, d);
    let r = e.sub(low, product);
    let raised = e.add(r, d);
    let over = e.cmp(IntCC::Ugt, r, q0);
    let q = e.select(over, q, next);
    let r = e.select(over, raised, r);
    let beyond = e.cmp(IntCC::Uge, r, d);
    let fixed = rarely(e, beyond, &[q, r], |e, values| {
        let one = e.word(1);
        let q = e.add(values[0], one);
        let r = e.sub(values[1], d);
        vec![q, r]
    });
    (fixed[0], fixed[1])
}

fn div_3x2(e: &mut Emit, u2: Value, u1: Value, u0: Value, high: Value, low: Value, v: Value) -> (Value, Value, Value) {
    let (q0, q1) = e.mul_wide(u2, v);
    let (q0, carry) = e.adds(q0, u1);
    let carry = e.widen(carry);
    let q1 = e.add(q1, u2);
    let q1 = e.add(q1, carry);
    let product = e.mul(q1, high);
    let r1 = e.sub(u1, product);
    let (t0, t1) = e.mul_wide(low, q1);
    let (r0, first) = e.subs(u0, t0);
    let first = e.widen(first);
    let r1 = e.sub(r1, t1);
    let r1 = e.sub(r1, first);
    let (less0, second) = e.subs(r0, low);
    let second = e.widen(second);
    let less1 = e.sub(r1, high);
    let less1 = e.sub(less1, second);
    let one = e.word(1);
    let next = e.add(q1, one);
    let over = e.cmp(IntCC::Uge, less1, q0);
    let q = e.select(over, q1, next);
    let r1 = e.select(over, r1, less1);
    let r0 = e.select(over, r0, less0);
    let beyond = e.wide_at_least(r1, r0, high, low);
    let fixed = rarely(e, beyond, &[q, r1, r0], |e, values| {
        let one = e.word(1);
        let q = e.add(values[0], one);
        let (r0, borrow) = e.subs(values[2], low);
        let borrow = e.widen(borrow);
        let r1 = e.sub(values[1], high);
        let r1 = e.sub(r1, borrow);
        vec![q, r1, r0]
    });
    (fixed[0], fixed[1], fixed[2])
}

pub fn addmod(builder: &mut FunctionBuilder) {
    let mut e = Emit { b: builder };
    let entry = e.b.entry_block();
    let params = e.b.block_params(entry).to_vec();
    let a = limbs(&params[..LIMBS]);
    let b = limbs(&params[LIMBS..2 * LIMBS]);
    let m = limbs(&params[2 * LIMBS..3 * LIMBS]);
    let done = e.b.create_block();
    let outputs: Vec<Value> = (0..LIMBS).map(|_| e.b.append_block_param(done, Type::I64)).collect();
    let zero = e.word(0);
    let nonzero = e.b.create_block();
    let zero_mod = e.b.create_block();
    let is_zero = e.kernel(Kernel::U256IsZero, &m)[0];
    e.b.brif(is_zero, zero_mod, &[], nonzero, &[]);
    e.b.set_cold(zero_mod);
    e.b.switch_to_block(zero_mod);
    e.b.jump(done, &[zero; LIMBS]);
    e.b.switch_to_block(nonzero);
    let a_less = e.kernel(Kernel::U256Lt, &[a.as_slice(), m.as_slice()].concat())[0];
    let b_less = e.kernel(Kernel::U256Lt, &[b.as_slice(), m.as_slice()].concat())[0];
    let both = e.both(a_less, b_less);
    let reduced = e.b.create_block();
    let reduce = e.b.create_block();
    e.b.brif(both, reduced, &[], reduce, &[]);
    e.b.switch_to_block(reduced);
    let direct = add_mod(&mut e, a, b, m);
    e.b.jump(done, &direct);
    e.b.switch_to_block(reduce);
    let qa = e.kernel(Kernel::U256DivRem, &[a.as_slice(), m.as_slice()].concat());
    let qb = e.kernel(Kernel::U256DivRem, &[b.as_slice(), m.as_slice()].concat());
    let ra = limbs(&qa[LIMBS..2 * LIMBS]);
    let rb = limbs(&qb[LIMBS..2 * LIMBS]);
    let result = add_mod(&mut e, ra, rb, m);
    e.b.jump(done, &result);
    e.b.switch_to_block(done);
    e.b.ret(&outputs);
}

pub fn mulmod(builder: &mut FunctionBuilder) {
    let mut e = Emit { b: builder };
    let entry = e.b.entry_block();
    let params = e.b.block_params(entry).to_vec();
    let a = limbs(&params[..LIMBS]);
    let b = limbs(&params[LIMBS..2 * LIMBS]);
    let m = limbs(&params[2 * LIMBS..3 * LIMBS]);
    let done = e.b.create_block();
    let outputs: Vec<Value> = (0..LIMBS).map(|_| e.b.append_block_param(done, Type::I64)).collect();
    let zero = e.word(0);
    let nonzero = e.b.create_block();
    let zero_mod = e.b.create_block();
    let is_zero = e.kernel(Kernel::U256IsZero, &m)[0];
    e.b.brif(is_zero, zero_mod, &[], nonzero, &[]);
    e.b.set_cold(zero_mod);
    e.b.switch_to_block(zero_mod);
    e.b.jump(done, &[zero; LIMBS]);

    e.b.switch_to_block(nonzero);
    let qa = e.kernel(Kernel::U256DivRem, &[a.as_slice(), m.as_slice()].concat());
    let qb = e.kernel(Kernel::U256DivRem, &[b.as_slice(), m.as_slice()].concat());
    let x0 = limbs(&qa[LIMBS..2 * LIMBS]);
    let y0 = limbs(&qb[LIMBS..2 * LIMBS]);
    let acc: Vec<Variable> = (0..LIMBS).map(|_| e.b.declare_var(Type::I64)).collect();
    let x: Vec<Variable> = (0..LIMBS).map(|_| e.b.declare_var(Type::I64)).collect();
    let y: Vec<Variable> = (0..LIMBS).map(|_| e.b.declare_var(Type::I64)).collect();
    let count = e.b.declare_var(Type::I64);
    for index in 0..LIMBS {
        e.b.def_var(acc[index], zero);
        e.b.def_var(x[index], x0[index]);
        e.b.def_var(y[index], y0[index]);
    }
    let limit = e.word(256);
    e.b.def_var(count, limit);
    let loop_block = e.b.create_block();
    let body = e.b.create_block();
    let finish = e.b.create_block();
    e.b.jump(loop_block, &[]);

    e.b.switch_to_block(loop_block);
    let count_now = e.b.use_var(count);
    let active = e.is_nonzero(count_now);
    e.b.brif(active, body, &[], finish, &[]);
    e.b.switch_to_block(finish);
    let result: Vec<Value> = acc.iter().map(|var| e.b.use_var(*var)).collect();
    e.b.jump(done, &result);

    e.b.switch_to_block(body);
    let xv = limbs(&x.iter().map(|var| e.b.use_var(*var)).collect::<Vec<_>>());
    let yv = limbs(&y.iter().map(|var| e.b.use_var(*var)).collect::<Vec<_>>());
    let av = limbs(&acc.iter().map(|var| e.b.use_var(*var)).collect::<Vec<_>>());
    let one = e.word(1);
    let bit = e.and(yv[0], one);
    let set_bit = e.b.create_block();
    let join = e.b.create_block();
    let merged: Vec<Value> = (0..LIMBS).map(|_| e.b.append_block_param(join, Type::I64)).collect();
    let bit_set = if armed(Canary::KernelMulModSkipsBit) {
        e.cmp(IntCC::Eq, zero, zero)
    } else {
        e.is_nonzero(bit)
    };
    e.b.brif(bit_set, set_bit, &[], join, &av);
    e.b.switch_to_block(set_bit);
    let added = add_mod(&mut e, av, xv, m);
    e.b.jump(join, &added);
    e.b.switch_to_block(join);
    let next_acc = limbs(&merged);
    let next_x = add_mod(&mut e, xv, xv, m);
    let next_y = e.kernel(Kernel::U256Shr, &[yv.as_slice(), &[one]].concat());
    for index in 0..LIMBS {
        e.b.def_var(acc[index], next_acc[index]);
        e.b.def_var(x[index], next_x[index]);
        e.b.def_var(y[index], next_y[index]);
    }
    let count_now = e.b.use_var(count);
    let next_count = e.sub(count_now, one);
    e.b.def_var(count, next_count);
    e.b.jump(loop_block, &[]);

    e.b.switch_to_block(done);
    e.b.ret(&outputs);
}

pub fn exp(builder: &mut FunctionBuilder) {
    let mut e = Emit { b: builder };
    let entry = e.b.entry_block();
    let params = e.b.block_params(entry).to_vec();
    let base = limbs(&params[..LIMBS]);
    let exponent = limbs(&params[LIMBS..2 * LIMBS]);
    let done = e.b.create_block();
    let outputs: Vec<Value> = (0..LIMBS).map(|_| e.b.append_block_param(done, Type::I64)).collect();
    let zero = e.word(0);
    let one = e.word(1);
    let result: Vec<Variable> = (0..LIMBS).map(|_| e.b.declare_var(Type::I64)).collect();
    let power: Vec<Variable> = (0..LIMBS).map(|_| e.b.declare_var(Type::I64)).collect();
    let e_bits: Vec<Variable> = (0..LIMBS).map(|_| e.b.declare_var(Type::I64)).collect();
    e.b.def_var(result[0], one);
    for &var in result.iter().skip(1) {
        e.b.def_var(var, zero);
    }
    for index in 0..LIMBS {
        e.b.def_var(power[index], base[index]);
        e.b.def_var(e_bits[index], exponent[index]);
    }
    let loop_block = e.b.create_block();
    let body = e.b.create_block();
    let finish = e.b.create_block();
    e.b.jump(loop_block, &[]);

    e.b.switch_to_block(loop_block);
    let e0 = e.b.use_var(e_bits[0]);
    let e1 = e.b.use_var(e_bits[1]);
    let e2 = e.b.use_var(e_bits[2]);
    let e3 = e.b.use_var(e_bits[3]);
    let low = e.or(e0, e1);
    let high = e.or(e2, e3);
    let any = e.or(low, high);
    let active = e.is_nonzero(any);
    e.b.brif(active, body, &[], finish, &[]);
    e.b.switch_to_block(finish);
    let values: Vec<Value> = result.iter().map(|var| e.b.use_var(*var)).collect();
    e.b.jump(done, &values);

    e.b.switch_to_block(body);
    let rv = limbs(&result.iter().map(|var| e.b.use_var(*var)).collect::<Vec<_>>());
    let pv = limbs(&power.iter().map(|var| e.b.use_var(*var)).collect::<Vec<_>>());
    let ev = limbs(&e_bits.iter().map(|var| e.b.use_var(*var)).collect::<Vec<_>>());
    let bit = e.and(ev[0], one);
    let set_bit = e.b.create_block();
    let join = e.b.create_block();
    let merged: Vec<Value> = (0..LIMBS).map(|_| e.b.append_block_param(join, Type::I64)).collect();
    let bit_set = e.is_nonzero(bit);
    e.b.brif(bit_set, set_bit, &[], join, &rv);
    e.b.switch_to_block(set_bit);
    let multiplied = e.kernel(Kernel::U256Mul, &[rv.as_slice(), pv.as_slice()].concat());
    e.b.jump(join, &multiplied);
    e.b.switch_to_block(join);
    let next_result = limbs(&merged);
    let squared = if armed(Canary::KernelExpSkipsSquare) {
        rv
    } else {
        limbs(&e.kernel(Kernel::U256Mul, &[pv.as_slice(), pv.as_slice()].concat()))
    };
    let shifted = e.kernel(Kernel::U256Shr, &[ev.as_slice(), &[one]].concat());
    for index in 0..LIMBS {
        e.b.def_var(result[index], next_result[index]);
        e.b.def_var(power[index], squared[index]);
        e.b.def_var(e_bits[index], shifted[index]);
    }
    e.b.jump(loop_block, &[]);

    e.b.switch_to_block(done);
    e.b.ret(&outputs);
}

fn add_mod(e: &mut Emit, a: Limbs, b: Limbs, m: Limbs) -> Limbs {
    let (r0, c0) = e.adds(a[0], b[0]);
    let (t1, f1) = e.adds(a[1], b[1]);
    let w0 = e.widen(c0);
    let (r1, c1) = e.adds(t1, w0);
    let carry1 = e.either(f1, c1);
    let (t2, f2) = e.adds(a[2], b[2]);
    let w1 = e.widen(carry1);
    let (r2, c2) = e.adds(t2, w1);
    let carry2 = e.either(f2, c2);
    let (t3, f3) = e.adds(a[3], b[3]);
    let w2 = e.widen(carry2);
    let (r3, c3) = e.adds(t3, w2);
    let carry3 = e.either(f3, c3);
    let sum = [r0, r1, r2, r3];
    let subtract = e.b.create_block();
    let check = e.b.create_block();
    let join = e.b.create_block();
    let merged: Vec<Value> = (0..LIMBS).map(|_| e.b.append_block_param(join, Type::I64)).collect();
    e.b.brif(carry3, subtract, &[], check, &[]);
    e.b.switch_to_block(check);
    let zero = e.word(0);
    let less = if armed(Canary::KernelAddModSkipsReduce) {
        e.cmp(IntCC::Eq, zero, zero)
    } else {
        e.kernel(Kernel::U256Lt, &[sum.as_slice(), m.as_slice()].concat())[0]
    };
    e.b.brif(less, join, &sum, subtract, &[]);
    e.b.switch_to_block(subtract);
    let difference = e.kernel(Kernel::U256Sub, &[sum.as_slice(), m.as_slice()].concat());
    e.b.jump(join, &difference);
    e.b.switch_to_block(join);
    limbs(&merged)
}
