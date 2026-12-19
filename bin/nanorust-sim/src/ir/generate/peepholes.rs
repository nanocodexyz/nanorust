use super::shapes::{INT_OPS, REGISTER_INTS, begin, inverse, swap_if, swapped};
use super::{FunctionGen, SLOT_BYTES, scalar_bits};
use nanorust_ir::{AtomicOrdering, BinaryOp, Block, CastOp, FunctionBuilder, IntCC, Lanes, MemFlags, OverflowOp, Type, UnaryOp};

pub const BIG_FRAME_BYTES: [u32; 3] = [8192, 8192, 70_000];
pub const BIG_FRAME_ALIGNS: [u32; 5] = [16, 4096, 8192, 8192, 65536];
pub const PEEPHOLE_COST: u64 = 8;
pub const PEEPHOLE_TYPES: [Type; 6] = [Type::I8, Type::I16, Type::I32, Type::I32, Type::I64, Type::I64];
pub const INT_LANES: [Lanes; 4] = [Lanes::I8x16, Lanes::I16x8, Lanes::I32x4, Lanes::I64x2];

impl FunctionGen<'_> {
    pub(super) fn select_slots(&mut self, builder: &mut FunctionBuilder) {
        let (first, second) = if self.slots.len() < 2 {
            let fresh = [builder.create_slot(SLOT_BYTES, 8), builder.create_slot(SLOT_BYTES, 8)];
            for slot in fresh {
                let base = builder.stack_addr(slot, 0);
                for offset in (0..SLOT_BYTES).step_by(8) {
                    let value = self.shape_value(builder, Type::I64);
                    builder.store(MemFlags::aligned(8), value, base, i32::try_from(offset).expect("small"));
                }
            }
            (fresh[0], fresh[1])
        } else {
            let first = self.shape.index(self.slots.len());
            let second = (first + 1 + self.shape.index(self.slots.len() - 1)) % self.slots.len();
            (self.slots[first], self.slots[second])
        };
        let offsets = [self.shape.below(7) * 8, self.shape.below(7) * 8];
        let cond = self.shape_condition(builder);
        let a = builder.stack_addr(first, i32::try_from(offsets[0]).expect("small"));
        let b = builder.stack_addr(second, i32::try_from(offsets[1]).expect("small"));
        let mut chosen = builder.select(cond, a, b);
        if self.shape.chance(300) {
            let eight = builder.iconst(Type::Ptr, 8);
            chosen = builder.binary(BinaryOp::Iadd, chosen, eight);
        }
        let ty = *self.shape.pick(&REGISTER_INTS);
        let bytes = ty.bytes();
        let offset = i32::try_from(self.shape.below(u64::from(8 / bytes)) * u64::from(bytes)).expect("small");
        match self.shape.below(8) {
            0 => {
                let value = self.shape_value(builder, ty);
                builder.store(MemFlags::aligned(bytes), value, chosen, offset);
            }
            1 => {
                let third = builder.stack_addr(first, 56);
                let length = builder.iconst(Type::I64, 8);
                builder.memmove(chosen, third, length);
            }
            2 => {
                let byte = self.shape_value(builder, Type::I8);
                let length = builder.iconst(Type::I64, 8);
                builder.memset(chosen, byte, length);
            }
            3 => {
                let null = builder.iconst(Type::Ptr, 0);
                let is_null = builder.icmp(IntCC::Eq, chosen, null);
                self.pool.push(is_null);
            }
            4 => {
                let other = self.shape_condition(builder);
                let third = builder.stack_addr(first, 48);
                chosen = builder.select(other, chosen, third);
            }
            _ => {}
        }
        let loaded = builder.load(ty, MemFlags::aligned(bytes), chosen, offset);
        self.pool.push(loaded);
    }

    pub(super) fn unreachable_arm(&mut self, builder: &mut FunctionBuilder) {
        let ty = *self.shape.pick(&[Type::I8, Type::I32, Type::I64]);
        let arms = *self.shape.pick(&[2u64, 4]);
        let key = self.masked(builder, ty, arms - 1);
        let holder = builder.create_slot(ty.bytes(), ty.bytes());
        let holder = builder.stack_addr(holder, 0);
        let opaque = MemFlags {
            volatile: true,
            ..MemFlags::aligned(ty.bytes())
        };
        builder.store(opaque, key, holder, 0);
        let key = builder.load(ty, opaque, holder, 0);
        let dead = builder.create_block();
        let join = builder.create_block();
        let result = builder.append_block_param(join, Type::I64);
        let live: Vec<Block> = if self.shape.chance(400) {
            let live = builder.create_block();
            let limit = builder.iconst(ty, u128::from(arms));
            let inside = builder.icmp(IntCC::Ult, key, limit);
            builder.brif(inside, live, &[], dead, &[]);
            vec![live]
        } else {
            let cases: Vec<(u128, Block)> = (0..arms).map(|arm| (u128::from(arm), builder.create_block())).collect();
            builder.switch(key, &cases, dead);
            cases.into_iter().map(|(_, block)| block).collect()
        };
        for block in live {
            begin(builder, block);
            let value = self.shape_value(builder, Type::I64);
            builder.jump(join, &[value]);
        }
        begin(builder, dead);
        builder.unreachable();
        begin(builder, join);
        self.pool.push(result);
    }

    pub(super) fn big_frame(&mut self, builder: &mut FunctionBuilder) {
        self.big_frame = true;
        let bytes = *self.shape.pick(&BIG_FRAME_BYTES);
        let align = *self.shape.pick(&BIG_FRAME_ALIGNS);
        let slot = builder.create_slot(bytes, align);
        let first = builder.stack_addr(slot, 0);
        let last = builder.stack_addr(slot, i32::try_from(bytes - 8).expect("small"));
        let x = self.shape_value(builder, Type::I64);
        let y = self.shape_value(builder, Type::I64);
        builder.store(MemFlags::aligned(8), x, first, 0);
        builder.store(MemFlags::aligned(8), y, last, 0);
        let bits = builder.cast(CastOp::Bitcast, Type::I64, first);
        let mask = builder.iconst(Type::I64, u128::from(align - 1));
        let low = builder.binary(BinaryOp::Band, bits, mask);
        let x = builder.load(Type::I64, MemFlags::aligned(8), first, 0);
        let y = builder.load(Type::I64, MemFlags::aligned(8), last, 0);
        self.pool.extend([low, x, y]);
    }

    pub(super) fn idiom(&mut self, builder: &mut FunctionBuilder) {
        let ty = *self.shape.pick(&PEEPHOLE_TYPES);
        let bits = u64::from(ty.bits());
        let a = self.shape_value(builder, ty);
        let b = self.shape_value(builder, ty);
        let flip = self.shape.chance(500);
        let made = match self.shape.below(14) {
            0 => {
                let cc = *self.shape.pick(IntCC::ALL);
                let outer = builder.icmp(cc, a, b);
                let inner = match self.shape.below(3) {
                    0 => outer,
                    1 => builder.icmp(inverse(cc), a, b),
                    _ => builder.icmp(swapped(inverse(cc)), b, a),
                };
                let c = self.shape_value(builder, ty);
                if flip {
                    let nested = builder.select(inner, a, b);
                    builder.select(outer, nested, c)
                } else {
                    let nested = builder.select(inner, b, c);
                    builder.select(outer, a, nested)
                }
            }
            1 => {
                let delta = scalar_bits(self.shape, ty);
                let up = builder.iconst(ty, delta);
                let down = builder.iconst(ty, delta.wrapping_neg() & ty.mask());
                let left = builder.binary(BinaryOp::Iadd, a, up);
                let right = builder.binary(BinaryOp::Iadd, b, down);
                builder.binary(BinaryOp::Iadd, left, right)
            }
            2 => {
                let (outer, inner) = if self.shape.chance(500) {
                    (BinaryOp::Band, BinaryOp::Bor)
                } else {
                    (BinaryOp::Bor, BinaryOp::Band)
                };
                let (left, right) = swap_if(self.shape.chance(500), b, a);
                let mixed = builder.binary(inner, left, right);
                let (left, right) = swap_if(flip, a, mixed);
                builder.binary(outer, left, right)
            }
            3 => {
                let (outer, inner) = if self.shape.chance(500) {
                    (BinaryOp::Bor, BinaryOp::Band)
                } else {
                    (BinaryOp::Band, BinaryOp::Bor)
                };
                let mask = self.shape_value(builder, ty);
                let (first, second) = swap_if(self.shape.chance(500), mask, a);
                let left = builder.binary(inner, first, second);
                let (first, second) = swap_if(self.shape.chance(500), mask, b);
                let right = builder.binary(inner, first, second);
                builder.binary(outer, left, right)
            }
            4 => {
                let amount = self.shape.between(1, bits - 1);
                let other = if self.shape.chance(800) {
                    bits - amount
                } else {
                    self.shape.between(1, bits - 1)
                };
                let right = builder.iconst(ty, u128::from(amount));
                let left = builder.iconst(ty, u128::from(other));
                let low = builder.binary(BinaryOp::Ushr, a, right);
                let high = builder.binary(BinaryOp::Ishl, a, left);
                let op = if self.shape.chance(500) { BinaryOp::Bor } else { BinaryOp::Iadd };
                let (left, right) = swap_if(flip, low, high);
                builder.binary(op, left, right)
            }
            5 => {
                let factor = builder.iconst(ty, u128::from(self.shape.between(0, 20)));
                let op = *self.shape.pick(&[OverflowOp::Umul, OverflowOp::Uadd]);
                let (value, flag) = match self.shape.below(3) {
                    0 => builder.overflow(op, a, factor),
                    1 => builder.overflow(op, factor, a),
                    _ => builder.overflow(op, a, a),
                };
                let limit = match self.shape.below(4) {
                    0 => 0,
                    1 => ty.mask(),
                    _ => u128::from(self.shape.below(5000)) & ty.mask(),
                };
                let limit = builder.iconst(ty, limit);
                let zero = builder.iconst(Type::I8, 0);
                if self.shape.chance(500) {
                    let clean = if self.shape.chance(500) {
                        builder.icmp(IntCC::Eq, flag, zero)
                    } else {
                        let one = builder.iconst(Type::I8, 1);
                        builder.binary(BinaryOp::Bxor, flag, one)
                    };
                    let cc = *self.shape.pick(&[IntCC::Ule, IntCC::Ult]);
                    let fits = builder.icmp(cc, value, limit);
                    let (left, right) = swap_if(flip, clean, fits);
                    builder.binary(BinaryOp::Band, left, right)
                } else {
                    let wrapped = builder.icmp(IntCC::Ne, flag, zero);
                    let cc = *self.shape.pick(&[IntCC::Ugt, IntCC::Uge]);
                    let over = builder.icmp(cc, value, limit);
                    let (left, right) = swap_if(flip, wrapped, over);
                    builder.binary(BinaryOp::Bor, left, right)
                }
            }
            6 => {
                let (above, below) = if self.shape.chance(500) {
                    (IntCC::Sgt, IntCC::Slt)
                } else {
                    (IntCC::Ugt, IntCC::Ult)
                };
                let narrow = *self.shape.pick(&[Type::I8, Type::I32]);
                let greater = builder.icmp(above, a, b);
                let less = if flip {
                    builder.icmp(swapped(below), b, a)
                } else {
                    builder.icmp(below, a, b)
                };
                let (greater, less) = if narrow == Type::I8 {
                    (greater, less)
                } else {
                    (
                        builder.cast(CastOp::Zext, narrow, greater),
                        builder.cast(CastOp::Zext, narrow, less),
                    )
                };
                let order = builder.binary(BinaryOp::Isub, greater, less);
                let key = *self.shape.pick(&[0u128, 1, narrow.mask()]);
                let key = builder.iconst(narrow, key);
                let cc = *self.shape.pick(IntCC::ALL);
                builder.icmp(cc, order, key)
            }
            7 => {
                let cond = self.shape_condition(builder);
                let key = scalar_bits(self.shape, ty);
                let constant = builder.iconst(ty, key);
                let other = match self.shape.below(3) {
                    0 => builder.iconst(ty, (key + 1) & ty.mask()),
                    1 => {
                        let one = builder.iconst(ty, 1);
                        let odd = builder.binary(BinaryOp::Bor, a, one);
                        let even = builder.iconst(ty, key & !1 & ty.mask());
                        let inner = self.shape_condition(builder);
                        builder.select(inner, odd, even)
                    }
                    _ => a,
                };
                let (kept, replaced) = swap_if(flip, constant, other);
                let picked = builder.select(cond, kept, replaced);
                let again = builder.iconst(ty, key);
                let cc = *self.shape.pick(&[IntCC::Eq, IntCC::Ne]);
                builder.icmp(cc, picked, again)
            }
            8 => {
                let mask = builder.iconst(ty, u128::from(self.shape.below(64)) & ty.mask());
                let small = builder.binary(BinaryOp::Band, a, mask);
                let delta = builder.iconst(ty, u128::from(self.shape.below(100)) & ty.mask());
                let moved = builder.binary(BinaryOp::Iadd, small, delta);
                let key = builder.iconst(ty, u128::from(self.shape.below(120)) & ty.mask());
                let cc = *self.shape.pick(IntCC::ALL);
                builder.icmp(cc, moved, key)
            }
            9 => {
                let ops = [BinaryOp::Ishl, BinaryOp::Ushr, BinaryOp::Sshr];
                let first = builder.iconst(ty, u128::from(self.shape.below(bits)));
                let second = builder.iconst(ty, u128::from(self.shape.below(bits)));
                let inner = builder.binary(*self.shape.pick(&ops), a, first);
                builder.binary(*self.shape.pick(&ops), inner, second)
            }
            10 => {
                let op = if self.shape.chance(500) { BinaryOp::Band } else { BinaryOp::Bor };
                let masks = [0u128, ty.mask(), 0x0f, ty.mask() ^ 0x0f, scalar_bits(self.shape, ty)];
                let first = builder.iconst(ty, *self.shape.pick(&masks));
                let second = builder.iconst(ty, *self.shape.pick(&masks));
                let inner = builder.binary(op, a, first);
                builder.binary(op, inner, second)
            }
            11 => {
                if ty == Type::I8 {
                    builder.unary(UnaryOp::Bnot, a)
                } else {
                    let covering = builder.iconst(ty, 0xff | scalar_bits(self.shape, ty));
                    let kept = match self.shape.below(3) {
                        0 => builder.binary(BinaryOp::Band, a, covering),
                        1 => builder.unary(UnaryOp::Bnot, a),
                        _ => builder.binary(BinaryOp::Bxor, covering, a),
                    };
                    builder.cast(CastOp::Trunc, Type::I8, kept)
                }
            }
            12 => {
                let slot = builder.create_slot(16, 8);
                let low = self.shape_value(builder, Type::I64);
                let high = self.shape_value(builder, Type::I64);
                let first = builder.stack_addr(slot, 0);
                let second = builder.stack_addr(slot, 0);
                builder.store(MemFlags::aligned(8), low, first, 0);
                builder.store(MemFlags::aligned(8), high, second, 8);
                let third = builder.stack_addr(slot, 0);
                let fourth = builder.stack_addr(slot, 0);
                let low = builder.load(Type::I64, MemFlags::aligned(8), third, 0);
                let high = builder.load(Type::I64, MemFlags::aligned(8), fourth, 8);
                self.pool.push(low);
                high
            }
            _ => {
                let narrow = *self.shape.pick(&[Type::I8, Type::I16]);
                let small = self.shape_value(builder, narrow);
                let other = self.shape_value(builder, narrow);
                let wide = builder.cast(CastOp::Zext, Type::I32, small);
                let cc = *self.shape.pick(IntCC::ALL);
                if self.shape.chance(500) {
                    let wide_other = builder.cast(CastOp::Zext, Type::I32, other);
                    builder.icmp(cc, wide, wide_other)
                } else {
                    let key = builder.iconst(Type::I32, u128::from(self.shape.below(0x1_0100)));
                    builder.icmp(cc, wide, key)
                }
            }
        };
        self.pool.push(made);
    }

    pub(super) fn fused(&mut self, builder: &mut FunctionBuilder) {
        let ty = *self.shape.pick(&PEEPHOLE_TYPES);
        let bytes = ty.bytes();
        let bits = u64::from(ty.bits());
        let a = self.shape_value(builder, ty);
        let b = self.shape_value(builder, ty);
        let wide = u64::from(self.features.wide);
        let vectors = u64::from(self.features.vectors);
        let made = match self.shape.weighted(&[1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, wide, vectors, vectors]) {
            0 => {
                let op = *self.shape.pick(&INT_OPS[..5]);
                let dead = builder.binary(op, a, b);
                let zero = builder.iconst(ty, 0);
                let cc = *self.shape.pick(IntCC::ALL);
                builder.icmp(cc, dead, zero)
            }
            1 => {
                let local = builder.create_slot(8, 8);
                let addr = builder.stack_addr(local, 0);
                let seed = self.shape_value(builder, Type::I64);
                builder.store(MemFlags::aligned(8), seed, addr, 0);
                let mut last = a;
                for _ in 0..self.shape.between(1, 3) {
                    let loaded = builder.load(ty, MemFlags::aligned(bytes), addr, 0);
                    let op = *self.shape.pick(&INT_OPS);
                    let operand = if self.shape.chance(300) {
                        builder.iconst(ty, u128::from(self.shape.below(200)))
                    } else {
                        self.shape_value(builder, ty)
                    };
                    let (left, right) = swap_if(self.shape.chance(700), operand, loaded);
                    last = builder.binary(op, left, right);
                    if self.shape.chance(700) {
                        builder.store(MemFlags::aligned(bytes), last, addr, 0);
                    }
                }
                if ty != Type::I64 && self.shape.chance(500) {
                    builder.store(MemFlags::aligned(bytes), last, addr, 0);
                    let again = builder.load(ty, MemFlags::aligned(bytes), addr, 0);
                    let op = if self.shape.chance(500) { CastOp::Sext } else { CastOp::Zext };
                    builder.cast(op, Type::I64, again)
                } else {
                    last
                }
            }
            2 => {
                let amount = if self.shape.chance(500) {
                    builder.iconst(ty, u128::from(self.shape.below(bits)))
                } else {
                    let mask = builder.iconst(ty, u128::from(bits - 1));
                    builder.binary(BinaryOp::Band, b, mask)
                };
                let one = builder.iconst(ty, 1);
                match self.shape.below(3) {
                    0 => {
                        let moved = builder.binary(BinaryOp::Ushr, a, amount);
                        builder.binary(BinaryOp::Band, moved, one)
                    }
                    1 => {
                        let bit = builder.binary(BinaryOp::Ishl, one, amount);
                        let kept = builder.binary(BinaryOp::Band, a, bit);
                        let zero = builder.iconst(ty, 0);
                        let cc = *self.shape.pick(&[IntCC::Eq, IntCC::Ne]);
                        builder.icmp(cc, kept, zero)
                    }
                    _ => {
                        let moved = builder.binary(BinaryOp::Ushr, a, amount);
                        if ty == Type::I8 {
                            moved
                        } else {
                            let narrow = builder.cast(CastOp::Trunc, Type::I8, moved);
                            let one = builder.iconst(Type::I8, 1);
                            builder.binary(BinaryOp::Band, narrow, one)
                        }
                    }
                }
            }
            3 => {
                let bit = builder.iconst(ty, 1u128 << self.shape.below(bits));
                let kept = builder.binary(BinaryOp::Band, a, bit);
                let zero = builder.iconst(ty, 0);
                let cc = *self.shape.pick(&[IntCC::Eq, IntCC::Ne]);
                let set = builder.icmp(cc, kept, zero);
                if self.shape.chance(500) {
                    let x = self.shape_value(builder, Type::I64);
                    let y = self.shape_value(builder, Type::I64);
                    builder.select(set, x, y)
                } else {
                    set
                }
            }
            4 => {
                let cond = self.shape_condition(builder);
                let other = match self.shape.below(3) {
                    0 => {
                        let one = builder.iconst(ty, 1);
                        builder.binary(BinaryOp::Iadd, b, one)
                    }
                    1 => builder.unary(UnaryOp::Bnot, b),
                    _ => builder.unary(UnaryOp::Ineg, b),
                };
                let (kept, replaced) = swap_if(self.shape.chance(500), other, a);
                builder.select(cond, kept, replaced)
            }
            5 => {
                let product = builder.binary(BinaryOp::Imul, a, b);
                builder.unary(UnaryOp::Ineg, product)
            }
            6 => {
                let shift = self.shape.below(bits);
                let mask = builder.iconst(ty, (scalar_bits(self.shape, ty) << shift) & ty.mask());
                let amount = builder.iconst(ty, u128::from(shift));
                let kept = builder.binary(BinaryOp::Band, a, mask);
                builder.binary(BinaryOp::Ushr, kept, amount)
            }
            7 => {
                let product = builder.binary(BinaryOp::Imul, a, b);
                let acc = self.shape_value(builder, ty);
                if self.shape.chance(500) {
                    builder.binary(BinaryOp::Iadd, acc, product)
                } else {
                    builder.binary(BinaryOp::Isub, acc, product)
                }
            }
            8 => {
                let cond = self.shape_condition(builder);
                let target = builder.create_block();
                let join = builder.create_block();
                let result = builder.append_block_param(join, ty);
                builder.brif(cond, target, &[], target, &[]);
                begin(builder, target);
                let bit = builder.iconst(ty, 1u128 << self.shape.below(bits));
                let kept = builder.binary(BinaryOp::Band, a, bit);
                builder.brif(kept, join, &[a], join, &[b]);
                begin(builder, join);
                result
            }
            9 => {
                let holder = builder.create_slot(8, 8);
                let pair = builder.create_slot(16, 8);
                let holder = builder.stack_addr(holder, 0);
                let target = builder.stack_addr(pair, 0);
                let low = self.shape_value(builder, Type::I64);
                let high = self.shape_value(builder, Type::I64);
                builder.store(MemFlags::aligned(8), low, target, 0);
                builder.store(MemFlags::aligned(8), high, target, 8);
                builder.atomic_store(AtomicOrdering::Relaxed, target, holder);
                let chased = builder.atomic_load(Type::Ptr, AtomicOrdering::Relaxed, holder);
                let first = builder.load(Type::I64, MemFlags::aligned(8), chased, 0);
                let second = builder.load(Type::I64, MemFlags::aligned(8), chased, 8);
                self.pool.push(first);
                second
            }
            10 => {
                let wide = if ty == Type::I8 { Type::I16 } else { ty };
                let narrow = Type::int_of_bytes(wide.bytes() / 2).expect("half width");
                let source = self.shape_value(builder, wide);
                let amount = builder.iconst(wide, u128::from(self.shape.between(1, u64::from(narrow.bits()))));
                let op = if self.shape.chance(500) { BinaryOp::Ushr } else { BinaryOp::Sshr };
                let moved = builder.binary(op, source, amount);
                builder.cast(CastOp::Trunc, narrow, moved)
            }
            11 => {
                let narrow = *self.shape.pick(&[Type::I8, Type::I16, Type::I32]);
                let x = self.shape_value(builder, narrow);
                let y = self.shape_value(builder, narrow);
                let op = if self.shape.chance(500) { CastOp::Zext } else { CastOp::Sext };
                let x = builder.cast(op, Type::I64, x);
                let y = builder.cast(op, Type::I64, y);
                let product = builder.binary(BinaryOp::Imul, x, y);
                let acc = self.shape_value(builder, Type::I64);
                builder.binary(BinaryOp::Iadd, acc, product)
            }
            12 => {
                let wide = self.shape_value(builder, Type::I128);
                let high = u128::from(self.shape.next_u64()) << 64;
                match self.shape.below(3) {
                    form @ (0 | 1) => {
                        let constant = builder.iconst(Type::I128, high);
                        builder.binary(if form == 0 { BinaryOp::Iadd } else { BinaryOp::Isub }, wide, constant)
                    }
                    _ => {
                        let divisor = builder.iconst(Type::I128, high | (1 << 127) | 1);
                        let op = if self.shape.chance(500) { BinaryOp::Udiv } else { BinaryOp::Urem };
                        builder.binary(op, wide, divisor)
                    }
                }
            }
            13 => {
                let lanes = *self.shape.pick(&INT_LANES);
                let lane = lanes.lane();
                let local = builder.create_slot(8, 8);
                let addr = builder.stack_addr(local, 0);
                let seed = self.shape_value(builder, Type::I64);
                builder.store(MemFlags::aligned(8), seed, addr, 0);
                let loaded = builder.load(lane, MemFlags::aligned(lane.bytes()), addr, 0);
                builder.splat(lanes, loaded)
            }
            _ => {
                let x = self.vector_value(builder);
                let y = self.vector_value(builder);
                if self.shape.chance(500) {
                    let cond = self.shape_condition(builder);
                    builder.select(cond, x, y)
                } else {
                    let lanes = *self.shape.pick(&INT_LANES);
                    let from = self.shape.below(u64::from(lanes.count())) as u8;
                    let to = self.shape.below(u64::from(lanes.count())) as u8;
                    let lane = builder.extract_lane(lanes, x, from);
                    builder.insert_lane(lanes, y, lane, to)
                }
            }
        };
        self.pool.push(made);
    }
}
