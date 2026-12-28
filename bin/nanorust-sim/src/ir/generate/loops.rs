use super::shapes::{REGISTER_INTS, begin, swap_if, swapped};
use super::{FunctionGen, LOOP_MULTIPLIER_MAX, REGION_DEPTH_MAX, SLOT_BYTES};
use nanorust_ir::{AtomicOrdering, BinaryOp, Block, CastOp, FunctionBuilder, IntCC, MemFlags, StackSlot, Type, Value};

pub const SCAN_BYTES: [u8; 8] = [0, 1, 0x20, 0x7f, 0x80, 0x81, 0xfe, 0xff];
pub const SCAN_NOISE_PER_MILLE: u64 = 60;
pub const SCAN_PLANT_PER_MILLE: u64 = 700;
pub const SCAN_CHAIN_MAX: u64 = 3;
pub const PREDICATE_DEPTH_MAX: u32 = 3;
pub const IV_TYPES: [Type; 4] = [Type::I64, Type::I64, Type::I32, Type::Ptr];
pub const COMPARE_TRIPS: [u64; 14] = [1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 48];
pub const ZERO_CHECK_BYTES: [u64; 10] = [1, 2, 3, 4, 7, 8, 9, 16, 33, 64];
pub const ZERO_CHECK_BURST_LOOPS: u64 = 52;
pub const ZERO_CHECK_BURST_PER_MILLE: u64 = 200;
pub const ZERO_CHECK_STEP_COST: u64 = 6;
pub const ZERO_CHECK_HEADER_VALUE_PER_MILLE: u64 = 300;
pub const ZERO_CHECK_HEADER_CURSOR_PER_MILLE: u64 = 500;
pub const SCAN_PAST_WEIGHT_VECOPT_OVERREADS: u64 = 0;
pub const SCAN_PAST_FILL: u8 = 0x41;
pub const SCAN_PAST_STOP: u8 = 0x20;
pub const SCAN_PAST_LIMIT_MIN: u64 = 80;
pub const SCAN_PAST_EXTRA_MASK: u64 = 15;
pub const PHASED_TRIPS_MIN: u64 = 3;
pub const PHASED_TRIPS_MAX: u64 = 12;
pub const FILL_UNIFORM_PER_MILLE: u64 = 400;
pub const PROMOTED_TRIPS_MAX: u64 = 8;

impl FunctionGen<'_> {
    fn bounded(&mut self, builder: &mut FunctionBuilder, ty: Type, max: u64) -> Value {
        if self.shape.chance(400) {
            let quarter = max / 4;
            let choices = [0, 1, quarter.saturating_sub(1), quarter, quarter + 1, max / 2, max - 1, max];
            return builder.iconst(ty, u128::from(*self.shape.pick(&choices)));
        }
        self.masked(builder, ty, max - 1)
    }

    pub(super) fn scan_buffer(&mut self, builder: &mut FunctionBuilder, common: u8, stop: u8, align: u32) -> (StackSlot, Value) {
        let slot = builder.create_slot(SLOT_BYTES, align);
        let base = builder.stack_addr(slot, 0);
        let mut bytes = [common; SLOT_BYTES as usize];
        for byte in &mut bytes {
            if self.shape.chance(SCAN_NOISE_PER_MILLE) {
                *byte = *self.shape.pick(&SCAN_BYTES);
            }
        }
        if self.shape.chance(SCAN_PLANT_PER_MILLE) {
            bytes[self.shape.index(bytes.len())] = stop;
        }
        for (index, chunk) in bytes.as_chunks::<8>().0.iter().enumerate() {
            let word = u64::from_le_bytes(*chunk);
            let value = builder.iconst(Type::I64, u128::from(word));
            builder.store(MemFlags::aligned(1), value, base, i32::try_from(index * 8).expect("small"));
        }
        if self.shape.chance(250) {
            let value = self.shape_value(builder, Type::I64);
            let offset = self.shape.below(u64::from(SLOT_BYTES / 8)) * 8;
            builder.store(MemFlags::aligned(1), value, base, i32::try_from(offset).expect("small"));
        }
        (slot, base)
    }

    fn element_addr(&mut self, builder: &mut FunctionBuilder, base: Value, iv: Value, bytes: u32) -> Value {
        let index = match builder.body.value_type(iv) {
            Type::Ptr => return iv,
            Type::I64 => builder.cast(CastOp::Bitcast, Type::Ptr, iv),
            _ => builder.cast(CastOp::Zext, Type::Ptr, iv),
        };
        let scaled = if bytes == 1 {
            index
        } else if self.shape.chance(500) {
            let amount = builder.iconst(Type::Ptr, u128::from(bytes.trailing_zeros()));
            builder.binary(BinaryOp::Ishl, index, amount)
        } else {
            let size = builder.iconst(Type::Ptr, u128::from(bytes));
            builder.binary(BinaryOp::Imul, index, size)
        };
        let (left, right) = swap_if(self.shape.chance(500), scaled, base);
        builder.binary(BinaryOp::Iadd, left, right)
    }

    fn loop_test(&mut self, builder: &mut FunctionBuilder, iv: Value, end: Value, stay: (Block, &[Value]), leave: (Block, &[Value])) {
        let (cc, stay_on_true) = *self
            .shape
            .pick(&[(IntCC::Ult, true), (IntCC::Ne, true), (IntCC::Uge, false), (IntCC::Eq, false)]);
        let cond = if self.shape.chance(300) {
            builder.icmp(swapped(cc), end, iv)
        } else {
            builder.icmp(cc, iv, end)
        };
        if stay_on_true {
            builder.brif(cond, stay.0, stay.1, leave.0, leave.1);
        } else {
            builder.brif(cond, leave.0, leave.1, stay.0, stay.1);
        }
    }

    fn byte_predicate(&mut self, builder: &mut FunctionBuilder, byte: Value, invariant: Value, depth: u32) -> Value {
        let nested = if depth < PREDICATE_DEPTH_MAX { 2 } else { 0 };
        match self.shape.weighted(&[8, 2, 2, 3, 2 * nested, nested]) {
            0 => {
                let cc = *self.shape.pick(IntCC::ALL);
                let constant = builder.iconst(Type::I8, u128::from(*self.shape.pick(&SCAN_BYTES)));
                let (left, right) = swap_if(self.shape.chance(300), byte, constant);
                builder.icmp(cc, left, right)
            }
            1 => {
                let cc = *self.shape.pick(&[IntCC::Eq, IntCC::Ne]);
                builder.icmp(cc, byte, invariant)
            }
            2 => {
                let mask = *self.shape.pick(&[0x80u8, 0xc0, 0x0f]);
                let key = *self.shape.pick(&[0, 0x80, mask]);
                let mask = builder.iconst(Type::I8, u128::from(mask));
                let masked = builder.binary(BinaryOp::Band, byte, mask);
                let key = builder.iconst(Type::I8, u128::from(key));
                let cc = *self.shape.pick(&[IntCC::Eq, IntCC::Ne]);
                builder.icmp(cc, masked, key)
            }
            3 => {
                let op = *self.shape.pick(&[BinaryOp::Iadd, BinaryOp::Isub]);
                let delta = builder.iconst(Type::I8, u128::from(*self.shape.pick(&[1u8, 0x30, 0x41, 0x61, 0x80])));
                let moved = builder.binary(op, byte, delta);
                let bound = builder.iconst(Type::I8, u128::from(*self.shape.pick(&[1u8, 10, 26, 0x80, 0xff])));
                let cc = *self.shape.pick(&[IntCC::Ult, IntCC::Ule, IntCC::Uge, IntCC::Ugt]);
                builder.icmp(cc, moved, bound)
            }
            4 => {
                let op = if self.shape.chance(500) { BinaryOp::Bor } else { BinaryOp::Band };
                let p = self.byte_predicate(builder, byte, invariant, depth + 1);
                let q = self.byte_predicate(builder, byte, invariant, depth + 1);
                builder.binary(op, p, q)
            }
            _ => {
                let p = self.byte_predicate(builder, byte, invariant, depth + 1);
                let one = builder.iconst(Type::I8, 1);
                builder.binary(BinaryOp::Bxor, p, one)
            }
        }
    }

    pub(super) fn byte_scan(&mut self, builder: &mut FunctionBuilder) {
        let stop = *self.shape.pick(&SCAN_BYTES);
        let common = *self.shape.pick(&SCAN_BYTES);
        let (_, base) = self.scan_buffer(builder, common, stop, 1);
        let iv_ty = *self.shape.pick(&IV_TYPES);
        let count_ty = if iv_ty == Type::I32 { Type::I32 } else { Type::I64 };
        let count = self.bounded(builder, count_ty, u64::from(SLOT_BYTES));
        let invariant = self.shape_value(builder, Type::I8);
        let switch_mode = self.shape.chance(250);
        let with_args = !switch_mode && self.shape.chance(500);
        let dirty = with_args && self.shape.chance(300);
        let cell = if iv_ty != Type::Ptr && self.shape.chance(250) {
            Some(if self.shape.chance(400) {
                let offset = builder.iconst(Type::Ptr, u128::from(self.shape.below(u64::from(SLOT_BYTES / 8)) * 8));
                builder.binary(BinaryOp::Iadd, base, offset)
            } else {
                let slot = builder.create_slot(8, 8);
                let addr = builder.stack_addr(slot, 0);
                let zero = builder.iconst(Type::I64, 0);
                builder.store(MemFlags::aligned(8), zero, addr, 0);
                addr
            })
        } else {
            None
        };
        let (start, end) = if iv_ty == Type::Ptr {
            let length = builder.cast(CastOp::Bitcast, Type::Ptr, count);
            (base, builder.binary(BinaryOp::Iadd, base, length))
        } else {
            (builder.iconst(iv_ty, 0), count)
        };
        let header = builder.create_block();
        let iv = builder.append_block_param(header, iv_ty);
        let taint = dirty.then(|| builder.append_block_param(header, Type::I64));
        let first = builder.create_block();
        let latch = builder.create_block();
        let found = builder.create_block();
        let done = builder.create_block();
        let join = builder.create_block();
        let position = builder.append_block_param(join, iv_ty);
        let tag = builder.append_block_param(join, Type::I64);
        if with_args {
            for block in [found, done] {
                builder.append_block_param(block, iv_ty);
                if dirty {
                    builder.append_block_param(block, Type::I64);
                }
            }
        }
        let mut initial = vec![start];
        if dirty {
            initial.push(self.shape_value(builder, Type::I64));
        }
        builder.jump(header, &initial);
        builder.switch_to_block(header);
        let mut exit_args = Vec::new();
        if with_args {
            exit_args.push(iv);
            exit_args.extend(taint);
        }
        self.loop_test(builder, iv, end, (first, &[]), (done, &exit_args));
        let chain = self.shape.between(1, SCAN_CHAIN_MAX);
        let switch_at = if switch_mode { self.shape.below(chain) } else { chain };
        begin(builder, first);
        let addr = self.element_addr(builder, base, iv, 1);
        let loaded = builder.load(Type::I8, MemFlags::aligned(1), addr, 0);
        for step in 0..chain {
            let next = if step + 1 == chain { latch } else { builder.create_block() };
            if step == switch_at {
                let first_case = self.shape.index(SCAN_BYTES.len());
                let cases = self.shape.between(1, 4) as usize;
                let to_found = self.shape.chance(500);
                let target = if to_found { found } else { next };
                let cases: Vec<(u128, Block)> = (0..cases)
                    .map(|case| (u128::from(SCAN_BYTES[(first_case + case) % SCAN_BYTES.len()]), target))
                    .collect();
                builder.switch(loaded, &cases, if to_found { next } else { found });
            } else {
                let stops = self.byte_predicate(builder, loaded, invariant, 0);
                if self.shape.chance(700) {
                    builder.brif(stops, found, &exit_args, next, &[]);
                } else {
                    builder.brif(stops, next, &[], found, &exit_args);
                }
            }
            begin(builder, next);
        }
        let one = builder.iconst(iv_ty, 1);
        let next = builder.binary(BinaryOp::Iadd, iv, one);
        if let Some(cell) = cell {
            builder.store(MemFlags::aligned(1), next, cell, 0);
        }
        let mut back = vec![next];
        if dirty {
            back.push(builder.iconst(Type::I64, u128::from(self.shape.below(4))));
        }
        builder.jump(header, &back);
        builder.seal_block(header);
        for (block, marker) in [(found, 1u128), (done, 2)] {
            begin(builder, block);
            let params = builder.block_params(block).to_vec();
            let marker = builder.iconst(Type::I64, marker);
            let at = params.first().copied().unwrap_or(iv);
            let marker = match params.get(1) {
                Some(taint) => builder.binary(BinaryOp::Bxor, *taint, marker),
                None => marker,
            };
            builder.jump(join, &[at, marker]);
        }
        begin(builder, join);
        let position = match iv_ty {
            Type::I64 => position,
            Type::I32 => builder.cast(CastOp::Zext, Type::I64, position),
            _ => {
                let distance = builder.binary(BinaryOp::Isub, position, base);
                builder.cast(CastOp::Bitcast, Type::I64, distance)
            }
        };
        self.pool.push(position);
        self.pool.push(tag);
        if let Some(cell) = cell {
            let seen = builder.load(Type::I64, MemFlags::aligned(1), cell, 0);
            self.pool.push(seen);
        }
    }

    pub(super) fn byte_compare(&mut self, builder: &mut FunctionBuilder) {
        let common = *self.shape.pick(&SCAN_BYTES);
        let stop = *self.shape.pick(&SCAN_BYTES);
        let (slot, base) = self.scan_buffer(builder, common, stop, 1);
        let start = self.shape.below(9);
        let displacement = if self.shape.chance(300) { self.shape.between(1, 4) } else { 0 };
        let room = u64::from(SLOT_BYTES) - start - displacement;
        let trip = (*self.shape.pick(&COMPARE_TRIPS)).min(room);
        let end = start + trip;
        let displacement = i32::try_from(displacement).expect("small");
        let kind = self.shape.below(4);
        let iv_ty = if kind == 3 { Type::I64 } else { *self.shape.pick(&IV_TYPES) };
        let zero_key = self.shape.chance(500);
        let invariant = self.shape_value(builder, Type::I8);
        let other = (kind == 3).then(|| {
            let copy = builder.create_slot(SLOT_BYTES, 1);
            let addr = builder.stack_addr(copy, 0);
            let length = builder.iconst(Type::I64, u128::from(SLOT_BYTES));
            builder.memcpy(addr, base, length);
            if self.shape.chance(500) {
                let changed = builder.iconst(Type::I8, u128::from(*self.shape.pick(&SCAN_BYTES)));
                let at = self.shape.below(u64::from(SLOT_BYTES));
                builder.store(MemFlags::aligned(1), changed, addr, i32::try_from(at).expect("small"));
            }
            addr
        });
        let exits = self.shape.below(if iv_ty == Type::I64 { 3 } else { 2 });
        let outside = [self.shape_value(builder, Type::I64), self.shape_value(builder, Type::I64)];
        let (first, last) = if iv_ty == Type::Ptr {
            let first = builder.stack_addr(slot, i32::try_from(start).expect("small"));
            let last = builder.stack_addr(slot, i32::try_from(end).expect("small"));
            (first, Some(last))
        } else {
            (builder.iconst(iv_ty, u128::from(start)), None)
        };
        let header = builder.create_block();
        let iv = builder.append_block_param(header, iv_ty);
        let latch = builder.create_block();
        let join = builder.create_block();
        let result = builder.append_block_param(join, Type::I64);
        builder.jump(header, &[first]);
        builder.switch_to_block(header);
        let last = match last {
            Some(last) => last,
            None => builder.iconst(iv_ty, u128::from(end)),
        };
        let done_arg = match exits {
            0 => builder.iconst(Type::I64, 1),
            1 => outside[0],
            _ => iv,
        };
        self.loop_test(builder, iv, last, (latch, &[]), (join, &[done_arg]));
        begin(builder, latch);
        let addr = self.element_addr(builder, base, iv, 1);
        let byte = builder.load(Type::I8, MemFlags::aligned(1), addr, displacement);
        let key = match (kind, other) {
            (0, _) => builder.iconst(Type::I8, u128::from(common)),
            (1, _) => builder.iconst(Type::I8, if zero_key { 0 } else { 0xff }),
            (_, None) => invariant,
            (_, Some(other)) => {
                let addr = self.element_addr(builder, other, iv, 1);
                builder.load(Type::I8, MemFlags::aligned(1), addr, displacement)
            }
        };
        let one = builder.iconst(iv_ty, 1);
        let next = builder.binary(BinaryOp::Iadd, iv, one);
        let early_arg = match exits {
            0 => builder.iconst(Type::I64, 0),
            1 => outside[1],
            _ => iv,
        };
        match self.shape.below(if kind == 1 && zero_key { 3 } else { 2 }) {
            0 => {
                let same = builder.icmp(IntCC::Eq, byte, key);
                builder.brif(same, header, &[next], join, &[early_arg]);
            }
            1 => {
                let differs = builder.icmp(IntCC::Ne, byte, key);
                builder.brif(differs, join, &[early_arg], header, &[next]);
            }
            _ => builder.brif(byte, join, &[early_arg], header, &[next]),
        }
        builder.seal_block(header);
        begin(builder, join);
        self.pool.push(result);
    }

    pub(super) fn reduce_loop(&mut self, builder: &mut FunctionBuilder) {
        let ty = *self.shape.pick(&[Type::I8, Type::I8, Type::I16, Type::I32, Type::I64]);
        let bytes = ty.bytes();
        let common = *self.shape.pick(&SCAN_BYTES);
        let stop = *self.shape.pick(&SCAN_BYTES);
        let (_, base) = self.scan_buffer(builder, common, stop, 16);
        let elements = u64::from(SLOT_BYTES / bytes);
        let displaced = self.shape.chance(200);
        let displacement = if displaced { i32::try_from(bytes).expect("small") } else { 0 };
        let iv_ty = *self.shape.pick(&IV_TYPES);
        let count_ty = if iv_ty == Type::I32 { Type::I32 } else { Type::I64 };
        let count = self.bounded(builder, count_ty, if displaced { elements / 2 } else { elements });
        let kind = self.shape.below(if ty == Type::I8 { 3 } else { 2 });
        let acc_ty = if kind == 2 { *self.shape.pick(&[Type::I32, Type::I64]) } else { ty };
        let initial = self.shape_value(builder, acc_ty);
        let needle = if self.shape.chance(500) {
            builder.iconst(Type::I8, u128::from(common))
        } else {
            self.shape_value(builder, Type::I8)
        };
        let post_test = self.shape.chance(350);
        let (start, end) = if iv_ty == Type::Ptr {
            let length = builder.cast(CastOp::Bitcast, Type::Ptr, count);
            let size = builder.iconst(Type::Ptr, u128::from(bytes));
            let length = builder.binary(BinaryOp::Imul, length, size);
            (base, builder.binary(BinaryOp::Iadd, base, length))
        } else {
            (builder.iconst(iv_ty, 0), count)
        };
        let header = builder.create_block();
        let iv = builder.append_block_param(header, iv_ty);
        let acc = builder.append_block_param(header, acc_ty);
        let exit = builder.create_block();
        let result = builder.append_block_param(exit, acc_ty);
        if post_test {
            let zero = builder.iconst(count_ty, 0);
            let any = builder.icmp(IntCC::Ne, count, zero);
            builder.brif(any, header, &[start, initial], exit, &[initial]);
            builder.switch_to_block(header);
        } else {
            let body = builder.create_block();
            builder.jump(header, &[start, initial]);
            builder.switch_to_block(header);
            self.loop_test(builder, iv, end, (body, &[]), (exit, &[acc]));
            begin(builder, body);
        }
        let addr = self.element_addr(builder, base, iv, bytes);
        let loaded = builder.load(ty, MemFlags::aligned(bytes), addr, displacement);
        let flip = self.shape.chance(500);
        let (left, right) = swap_if(flip, acc, loaded);
        let reduced = match kind {
            0 => {
                let op = *self.shape.pick(&[BinaryOp::Iadd, BinaryOp::Bxor, BinaryOp::Bor, BinaryOp::Band]);
                builder.binary(op, left, right)
            }
            1 => {
                let cc = *self.shape.pick(&[
                    IntCC::Ult,
                    IntCC::Ule,
                    IntCC::Ugt,
                    IntCC::Uge,
                    IntCC::Slt,
                    IntCC::Sle,
                    IntCC::Sgt,
                    IntCC::Sge,
                ]);
                let keep = builder.icmp(cc, left, right);
                let (kept, other) = swap_if(self.shape.chance(500), loaded, acc);
                builder.select(keep, kept, other)
            }
            _ => {
                let (left, right) = swap_if(flip, loaded, needle);
                let hit = builder.icmp(IntCC::Eq, left, right);
                if self.shape.chance(500) {
                    let wide = builder.cast(CastOp::Zext, acc_ty, hit);
                    builder.binary(BinaryOp::Iadd, acc, wide)
                } else {
                    let one = builder.iconst(acc_ty, 1);
                    let more = builder.binary(BinaryOp::Iadd, acc, one);
                    builder.select(hit, more, acc)
                }
            }
        };
        let stride = if iv_ty == Type::Ptr { u128::from(bytes) } else { 1 };
        let step = builder.iconst(iv_ty, stride);
        let (left, right) = swap_if(self.shape.chance(300), iv, step);
        let next = builder.binary(BinaryOp::Iadd, left, right);
        if post_test {
            let cc = *self.shape.pick(&[IntCC::Ult, IntCC::Ne]);
            let more = builder.icmp(cc, next, end);
            builder.brif(more, header, &[next, reduced], exit, &[reduced]);
        } else {
            builder.jump(header, &[next, reduced]);
        }
        builder.seal_block(header);
        begin(builder, exit);
        self.pool.push(result);
    }

    pub(super) fn zero_check(&mut self, builder: &mut FunctionBuilder) {
        let burst = if self.multiplier == 1 && self.shape.chance(ZERO_CHECK_BURST_PER_MILLE) {
            ZERO_CHECK_BURST_LOOPS
        } else {
            1
        };
        let from_header = self
            .shape
            .chance(ZERO_CHECK_HEADER_VALUE_PER_MILLE)
            .then(|| self.shape.chance(ZERO_CHECK_HEADER_CURSOR_PER_MILLE));
        for _ in 0..burst {
            self.zero_check_loop(builder, from_header);
        }
    }

    fn zero_check_loop(&mut self, builder: &mut FunctionBuilder, from_header: Option<bool>) {
        let length = *self.shape.pick(&ZERO_CHECK_BYTES);
        if !self.spend((length + 4) * ZERO_CHECK_STEP_COST) {
            return;
        }
        let slot = builder.create_slot(SLOT_BYTES, 8);
        let base = builder.stack_addr(slot, 0);
        let zero = builder.iconst(Type::I8, 0);
        let whole = builder.iconst(Type::I64, u128::from(SLOT_BYTES));
        builder.memset(base, zero, whole);
        if self.shape.chance(500) {
            let value = self.shape_value(builder, Type::I8);
            let at = self.shape.below(u64::from(SLOT_BYTES));
            builder.store(MemFlags::aligned(1), value, base, i32::try_from(at).expect("small"));
        }
        let offset = self.shape.below(u64::from(SLOT_BYTES) - length + 1);
        let start = builder.stack_addr(slot, i32::try_from(offset).expect("small"));
        let length = builder.iconst(Type::Ptr, u128::from(length));
        let end = builder.binary(BinaryOp::Iadd, start, length);
        let header = builder.create_block();
        let cursor = builder.append_block_param(header, Type::Ptr);
        let body = builder.create_block();
        let all_zero = builder.create_block();
        let non_zero = builder.create_block();
        let join = builder.create_block();
        let result = builder.append_block_param(join, Type::I64);
        builder.jump(header, &[start]);
        builder.switch_to_block(header);
        let marker = u128::from(self.shape.next_u64());
        let header_value = from_header.map(|from_cursor| {
            if from_cursor {
                (builder.cast(CastOp::Bitcast, Type::I64, cursor), true)
            } else {
                (builder.iconst(Type::I64, marker), false)
            }
        });
        if self.shape.chance(500) {
            let at_end = builder.icmp(IntCC::Eq, cursor, end);
            builder.brif(at_end, all_zero, &[], body, &[]);
        } else {
            let more = builder.icmp(IntCC::Ne, cursor, end);
            builder.brif(more, body, &[], all_zero, &[]);
        }
        begin(builder, body);
        let byte = builder.load(Type::I8, MemFlags::aligned(1), cursor, 0);
        let one = builder.iconst(Type::Ptr, 1);
        let next = builder.binary(BinaryOp::Iadd, cursor, one);
        match self.shape.below(3) {
            0 => {
                let zero = builder.iconst(Type::I8, 0);
                let clear = builder.icmp(IntCC::Eq, byte, zero);
                builder.brif(clear, header, &[next], non_zero, &[]);
            }
            1 => {
                let zero = builder.iconst(Type::I8, 0);
                let set = builder.icmp(IntCC::Ne, byte, zero);
                builder.brif(set, non_zero, &[], header, &[next]);
            }
            _ => builder.brif(byte, non_zero, &[], header, &[next]),
        }
        builder.seal_block(header);
        begin(builder, all_zero);
        let value = match header_value {
            Some((cursor, true)) => {
                let origin = builder.cast(CastOp::Bitcast, Type::I64, start);
                builder.binary(BinaryOp::Isub, cursor, origin)
            }
            Some((value, false)) => value,
            None => builder.iconst(Type::I64, marker),
        };
        builder.jump(join, &[value]);
        begin(builder, non_zero);
        let value = builder.iconst(Type::I64, 2);
        builder.jump(join, &[value]);
        begin(builder, join);
        self.pool.push(result);
    }

    pub(super) fn byte_scan_past(&mut self, builder: &mut FunctionBuilder) {
        let slot = builder.create_slot(SLOT_BYTES, 1);
        let base = builder.stack_addr(slot, 0);
        let filler = builder.iconst(Type::I8, u128::from(SCAN_PAST_FILL));
        let length = builder.iconst(Type::I64, u128::from(SLOT_BYTES));
        builder.memset(base, filler, length);
        let stop = builder.iconst(Type::I8, u128::from(SCAN_PAST_STOP));
        let at = self.shape.between(u64::from(SLOT_BYTES) - 8, u64::from(SLOT_BYTES) - 1);
        builder.store(MemFlags::aligned(1), stop, base, i32::try_from(at).expect("small"));
        let skip = self.shape.between(1, 7);
        let start = builder.stack_addr(slot, i32::try_from(skip).expect("small"));
        let extra = self.masked(builder, Type::I64, SCAN_PAST_EXTRA_MASK);
        let least = builder.iconst(Type::I64, u128::from(SCAN_PAST_LIMIT_MIN));
        let limit = builder.binary(BinaryOp::Iadd, extra, least);
        let header = builder.create_block();
        let index = builder.append_block_param(header, Type::I64);
        let body = builder.create_block();
        let latch = builder.create_block();
        let join = builder.create_block();
        let position = builder.append_block_param(join, Type::I64);
        let zero = builder.iconst(Type::I64, 0);
        builder.jump(header, &[zero]);
        builder.switch_to_block(header);
        let more = builder.icmp(IntCC::Ult, index, limit);
        builder.brif(more, body, &[], join, &[index]);
        begin(builder, body);
        let addr = self.element_addr(builder, start, index, 1);
        let byte = builder.load(Type::I8, MemFlags::aligned(1), addr, 0);
        let hit = builder.icmp(IntCC::Eq, byte, stop);
        builder.brif(hit, join, &[index], latch, &[]);
        begin(builder, latch);
        let one = builder.iconst(Type::I64, 1);
        let next = builder.binary(BinaryOp::Iadd, index, one);
        builder.jump(header, &[next]);
        builder.seal_block(header);
        begin(builder, join);
        self.pool.push(position);
    }

    pub(super) fn phased_loop(&mut self, builder: &mut FunctionBuilder, depth: u32) {
        let trips = self.shape.between(PHASED_TRIPS_MIN, PHASED_TRIPS_MAX);
        if depth >= REGION_DEPTH_MAX || self.multiplier * (trips + 1) > LOOP_MULTIPLIER_MAX {
            return;
        }
        let phase = self.shape.between(1, trips - 1);
        let saved = self.pool.len();
        let outer = builder.create_block();
        let outer_index = builder.append_block_param(outer, Type::I32);
        let outer_acc = builder.append_block_param(outer, Type::I64);
        let test = builder.create_block();
        let index = builder.append_block_param(test, Type::I32);
        let acc = builder.append_block_param(test, Type::I64);
        let split = builder.create_block();
        let inner = builder.create_block();
        let exit = self.open_merge(builder, &[Type::I64]);
        let zero = builder.iconst(Type::I32, 0);
        let initial = self.shape_value(builder, Type::I64);
        builder.jump(outer, &[zero, initial]);
        builder.switch_to_block(outer);
        builder.jump(test, &[outer_index, outer_acc]);
        builder.switch_to_block(test);
        let limit = builder.iconst(Type::I32, u128::from(trips));
        if self.shape.chance(500) {
            let more = builder.icmp(IntCC::Ult, index, limit);
            builder.brif(more, split, &[], exit, &[acc]);
        } else {
            let over = builder.icmp(IntCC::Uge, index, limit);
            builder.brif(over, exit, &[acc], split, &[]);
        }
        begin(builder, split);
        let one = builder.iconst(Type::I32, 1);
        let next = builder.binary(BinaryOp::Iadd, index, one);
        let key = builder.iconst(Type::I32, u128::from(phase));
        match self.shape.below(3) {
            0 => {
                let late = builder.icmp(IntCC::Uge, index, key);
                builder.brif(late, inner, &[], outer, &[next, acc]);
            }
            1 => {
                let early = builder.icmp(IntCC::Ult, index, key);
                builder.brif(early, outer, &[next, acc], inner, &[]);
            }
            _ => {
                let late = builder.icmp(IntCC::Ule, key, index);
                builder.brif(late, inner, &[], outer, &[next, acc]);
            }
        }
        builder.seal_block(outer);
        begin(builder, inner);
        self.pool.extend([index, next, acc]);
        let before = self.multiplier;
        self.multiplier = before * (trips + 1);
        self.region(builder, depth + 1);
        self.multiplier = before;
        let step = builder.iconst(Type::I32, 1);
        let stepped = builder.binary(BinaryOp::Iadd, index, step);
        let created = self.pool[saved..].to_vec();
        let folded = self.fold(builder, &created);
        builder.jump(test, &[stepped, folded]);
        builder.seal_block(test);
        self.land(builder, exit, saved);
    }

    pub(super) fn promoted_cell(&mut self, builder: &mut FunctionBuilder) {
        let extra = self.masked(builder, Type::I32, PROMOTED_TRIPS_MAX - 1);
        let ty = *self.shape.pick(&REGISTER_INTS);
        let flags = MemFlags::aligned(ty.bytes());
        let holder = builder.create_slot(8, 8);
        let cell = builder.create_slot(16, 8);
        let holder = builder.stack_addr(holder, 0);
        let target = builder.stack_addr(cell, 0);
        for offset in [0, 8] {
            let value = self.shape_value(builder, Type::I64);
            builder.store(MemFlags::aligned(8), value, target, offset);
        }
        builder.atomic_store(AtomicOrdering::Relaxed, target, holder);
        let opaque = builder.atomic_load(Type::Ptr, AtomicOrdering::Relaxed, holder);
        let offset = *self.shape.pick(&[0, 8]);
        let operand = self.shape_value(builder, ty);
        let op = *self.shape.pick(&[BinaryOp::Iadd, BinaryOp::Bxor, BinaryOp::Imul]);
        let header = builder.create_block();
        let index = builder.append_block_param(header, Type::I32);
        let latch = builder.create_block();
        let exit = builder.create_block();
        let zero = builder.iconst(Type::I32, 0);
        builder.jump(header, &[zero]);
        builder.switch_to_block(header);
        let seen = builder.load(ty, flags, opaque, offset);
        let next = builder.binary(op, seen, operand);
        if !self.shape.chance(300) {
            let update = builder.create_block();
            let bit = builder.iconst(Type::I32, 1 << self.shape.below(3));
            let odd = builder.binary(BinaryOp::Band, index, bit);
            builder.brif(odd, update, &[], latch, &[]);
            begin(builder, update);
        }
        builder.store(flags, next, opaque, offset);
        builder.jump(latch, &[]);
        begin(builder, latch);
        let one = builder.iconst(Type::I32, 1);
        let stepped = builder.binary(BinaryOp::Iadd, index, one);
        let more = builder.icmp(IntCC::Ule, stepped, extra);
        builder.brif(more, header, &[stepped], exit, &[]);
        builder.seal_block(header);
        begin(builder, exit);
        let last = builder.load(ty, flags, opaque, offset);
        self.pool.push(last);
    }

    pub(super) fn range_facts(&mut self, builder: &mut FunctionBuilder) {
        let ty = *self.shape.pick(&[Type::I32, Type::I64]);
        let length = self.masked(builder, ty, 63);
        let join = builder.create_block();
        let result = builder.append_block_param(join, Type::I64);
        if self.shape.chance(400) {
            let chunk = *self.shape.pick(&[2u128, 4, 8]);
            let step = *self.shape.pick(&[1u128, chunk]);
            let chunk = builder.iconst(ty, chunk);
            let header = builder.create_block();
            let index = builder.append_block_param(header, ty);
            let acc = builder.append_block_param(header, Type::I64);
            let zero = builder.iconst(ty, 0);
            let initial = self.shape_value(builder, Type::I64);
            let enough = builder.icmp(IntCC::Ule, chunk, length);
            builder.brif(enough, header, &[zero, initial], join, &[initial]);
            builder.switch_to_block(header);
            let inside = builder.icmp(IntCC::Ult, index, length);
            let end = builder.binary(BinaryOp::Iadd, index, chunk);
            let whole = builder.icmp(IntCC::Ule, end, length);
            let inside = builder.cast(CastOp::Zext, Type::I64, inside);
            let whole = builder.cast(CastOp::Zext, Type::I64, whole);
            let three = builder.iconst(Type::I64, 3);
            let mixed = builder.binary(BinaryOp::Imul, acc, three);
            let mixed = builder.binary(BinaryOp::Iadd, mixed, inside);
            let mixed = builder.binary(BinaryOp::Iadd, mixed, whole);
            let step = builder.iconst(ty, step);
            let next = builder.binary(BinaryOp::Iadd, index, step);
            let reach = builder.binary(BinaryOp::Iadd, next, chunk);
            let cc = if self.shape.chance(700) { IntCC::Ule } else { IntCC::Ult };
            let more = builder.icmp(cc, reach, length);
            builder.brif(more, header, &[next, mixed], join, &[mixed]);
            builder.seal_block(header);
        } else {
            let index = self.masked(builder, ty, 63);
            let count = self.masked(builder, ty, 15);
            let other = self.masked(builder, ty, 63);
            let inner = builder.create_block();
            let innermost = builder.create_block();
            let last = builder.create_block();
            let zero = builder.iconst(Type::I64, 0);
            let inside = builder.icmp(IntCC::Ult, index, length);
            builder.brif(inside, inner, &[], join, &[zero]);
            begin(builder, inner);
            let delta = builder.iconst(ty, u128::from(self.shape.below(4)));
            let moved = builder.binary(BinaryOp::Iadd, index, delta);
            let cc = *self.shape.pick(IntCC::ALL);
            let first = builder.icmp(cc, index, moved);
            let first = builder.cast(CastOp::Zext, Type::I64, first);
            let rest = builder.binary(BinaryOp::Isub, length, index);
            let fits = builder.icmp(IntCC::Ule, count, rest);
            builder.brif(fits, innermost, &[], join, &[first]);
            begin(builder, innermost);
            let end = builder.binary(BinaryOp::Iadd, index, count);
            let delta = builder.iconst(ty, u128::from(self.shape.below(4)));
            let end = builder.binary(BinaryOp::Iadd, end, delta);
            let cc = *self.shape.pick(IntCC::ALL);
            let second = builder.icmp(cc, end, length);
            let second = builder.cast(CastOp::Zext, Type::I64, second);
            let two = builder.iconst(Type::I64, 2);
            let second = builder.binary(BinaryOp::Iadd, second, two);
            let before = builder.icmp(IntCC::Ult, other, index);
            builder.brif(before, last, &[], join, &[second]);
            begin(builder, last);
            let cc = *self.shape.pick(IntCC::ALL);
            let third = builder.icmp(cc, other, length);
            let third = builder.cast(CastOp::Zext, Type::I64, third);
            let four = builder.iconst(Type::I64, 4);
            let third = builder.binary(BinaryOp::Iadd, third, four);
            builder.jump(join, &[third]);
        }
        begin(builder, join);
        self.pool.push(result);
    }

    pub(super) fn fill_single(&mut self, builder: &mut FunctionBuilder) {
        let shift = self.shape.below(4) as u32;
        let stride = 1u32 << shift;
        let ty = Type::int_of_bytes(stride).expect("power of two up to 8");
        let elements = u64::from(SLOT_BYTES / stride);
        let slot = builder.create_slot(SLOT_BYTES, 8);
        let base = builder.stack_addr(slot, 0);
        let zero = builder.iconst(Type::I8, 0);
        let length = builder.iconst(Type::I64, u128::from(SLOT_BYTES));
        builder.memset(base, zero, length);
        let last = self.shape.below(elements);
        let value = if self.shape.chance(FILL_UNIFORM_PER_MILLE) {
            u128::from(*self.shape.pick(&SCAN_BYTES)) * (ty.mask() / 0xff)
        } else {
            u128::from(self.shape.next_u64()) & ty.mask()
        };
        let value = builder.iconst(ty, value);
        let header = builder.create_block();
        let index = builder.append_block_param(header, Type::I64);
        let exit = builder.create_block();
        let start = builder.iconst(Type::I64, 0);
        builder.jump(header, &[start]);
        builder.switch_to_block(header);
        let addr = self.element_addr(builder, base, index, stride);
        builder.store(MemFlags::aligned(stride), value, addr, 0);
        let one = builder.iconst(Type::I64, 1);
        let (left, right) = swap_if(self.shape.chance(300), index, one);
        let next = builder.binary(BinaryOp::Iadd, left, right);
        let last = builder.iconst(Type::I64, u128::from(last));
        let (left, right) = swap_if(self.shape.chance(300), index, last);
        let more = builder.icmp(IntCC::Ne, left, right);
        builder.brif(more, header, &[next], exit, &[]);
        builder.seal_block(header);
        begin(builder, exit);
        for offset in (0..SLOT_BYTES).step_by(8) {
            if self.shape.chance(400) {
                let seen = builder.load(Type::I64, MemFlags::aligned(8), base, i32::try_from(offset).expect("small"));
                self.pool.push(seen);
            }
        }
    }
}
