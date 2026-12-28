use super::loops::SCAN_BYTES;
use super::shapes::{INT_OPS, REGISTER_INTS, VARIABLE_LENGTH_BYTES_MAX, begin, swap_if};
use super::{DATA_BYTES, FunctionGen, SLOT_BYTES};
use nanorust_ir::{
    BinaryOp, CastOp, Data, DataId, DataInit, FuncId, FunctionBuilder, IntCC, Linkage, MemFlags, Module, ParamKind, Reloc, SigId,
    Signature, SymbolRef, Type, UnaryOp, Value, Visibility,
};
use nanorust_sim_core::Prng;

pub const LIBC_PER_MILLE: u64 = 600;
pub const COMPARE_BYTES: [u64; 17] = [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 16, 20, 24, 28, 32, 33, 64];
pub const HEAP_BYTES: [u64; 6] = [8, 16, 32, 64, 8192, 8193];
pub const RECURSION_DEPTH_MAX: u64 = 7;
pub const RECORD_FIELDS: u32 = 4;
pub const CONST_DATA_RELOC_BYTES: u64 = 24;
pub const LEAF_PARAMS_MAX: u64 = 6;
pub const LEAF_STEPS_MAX: u64 = 60;
pub const LEAF_LOCALS_MAX: u64 = 4;
pub const LEAF_TRIPS_MASK: u128 = 15;

#[derive(Clone, Copy)]
pub(super) struct Libc {
    memcmp: FuncId,
    bcmp: FuncId,
    malloc: FuncId,
    calloc: FuncId,
    free: FuncId,
}

#[derive(Clone, Copy)]
pub(super) struct Helpers {
    record: FuncId,
    forward: FuncId,
    recurse_sig: SigId,
    pub(super) leaf: FuncId,
    pub(super) zeros: DataId,
    constants: DataId,
}

pub(super) fn declare_libc(module: &mut Module) -> Libc {
    let mut import = |name: &str, params: &[Type], returns: &[Type]| {
        module.declare_func(name, Signature::new(params, returns), Linkage::Import, Visibility::Default)
    };
    Libc {
        memcmp: import("memcmp", &[Type::Ptr, Type::Ptr, Type::Ptr], &[Type::I32]),
        bcmp: import("bcmp", &[Type::Ptr, Type::Ptr, Type::Ptr], &[Type::I32]),
        malloc: import("malloc", &[Type::I64], &[Type::Ptr]),
        calloc: import("calloc", &[Type::I64, Type::I64], &[Type::Ptr]),
        free: import("free", &[Type::Ptr], &[]),
    }
}

pub(super) fn declare_helpers(module: &mut Module, shape: &mut Prng) -> Helpers {
    let (record, forward) = declare_records(module, shape);
    let (recurse, recurse_sig) = declare_recurse(module, shape);
    let leaf = declare_leaf(module, shape);
    let zeros = module.declare_data(Data {
        name: "zeros".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 16,
        mutable: true,
        tls: false,
        section: None,
        init: Some(DataInit::Zeros(u64::from(DATA_BYTES))),
    });
    let own = DataId::new(module.datas.len());
    let mut bytes: Vec<u8> = (0..DATA_BYTES).map(|_| shape.next_u64() as u8).collect();
    bytes[..CONST_DATA_RELOC_BYTES as usize].fill(0);
    let reloc = |offset, target, addend| Reloc { offset, target, addend };
    let relocs = vec![
        reloc(0, SymbolRef::Func(recurse), 0),
        reloc(8, SymbolRef::Data(zeros), 8),
        reloc(16, SymbolRef::Data(own), 32),
    ];
    let constants = module.declare_data(Data {
        name: "constants".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: *shape.pick(&[8, 16]),
        mutable: false,
        tls: false,
        section: None,
        init: Some(DataInit::Bytes { bytes, relocs }),
    });
    assert_eq!(constants, own);
    Helpers {
        record,
        forward,
        recurse_sig,
        leaf,
        zeros,
        constants,
    }
}

fn declare_records(module: &mut Module, shape: &mut Prng) -> (FuncId, FuncId) {
    let mut sig = Signature::new(&[Type::Ptr, Type::I64, Type::I64], &[]);
    sig.params[0].kind = ParamKind::Sret;
    let bytes = u128::from(RECORD_FIELDS * 8);
    let record = module.declare_func("record", sig.clone(), Linkage::Local, Visibility::Default);
    let mut builder = FunctionBuilder::new(&sig);
    let params = builder.block_params(builder.entry_block()).to_vec();
    let (out, x, y) = (params[0], params[1], params[2]);
    let mixed = builder.binary(BinaryOp::Bxor, x, y);
    let sum = builder.binary(BinaryOp::Iadd, x, y);
    let through = shape.chance(500).then(|| {
        let slot = builder.create_slot(RECORD_FIELDS * 8, 8);
        builder.stack_addr(slot, 0)
    });
    for (field, at) in [x, y, mixed, sum].into_iter().zip((0..).step_by(8)) {
        builder.store(MemFlags::aligned(8), field, through.unwrap_or(out), at);
    }
    if let Some(local) = through {
        let length = builder.iconst(Type::I64, bytes);
        builder.memcpy(out, local, length);
    }
    builder.ret(&[]);
    module.funcs[record.index()].body = Some(builder.finish());

    let forward = module.declare_func("forward", sig.clone(), Linkage::Local, Visibility::Default);
    let mut builder = FunctionBuilder::new(&sig);
    let params = builder.block_params(builder.entry_block()).to_vec();
    let (out, x, y) = (params[0], params[1], params[2]);
    let temporary = builder.create_slot(RECORD_FIELDS * 8, 8);
    let local = builder.stack_addr(temporary, 0);
    let swapped = builder.binary(BinaryOp::Isub, y, x);
    builder.call(record, &[local, swapped, x], &[]);
    if shape.chance(300) {
        builder.store(MemFlags::aligned(8), y, out, 0);
    }
    let length = builder.iconst(Type::I64, bytes);
    builder.memcpy(out, local, length);
    builder.ret(&[]);
    module.funcs[forward.index()].body = Some(builder.finish());
    (record, forward)
}

fn declare_recurse(module: &mut Module, shape: &mut Prng) -> (FuncId, SigId) {
    let sig = Signature::new(&[Type::I32, Type::I64], &[Type::I64]);
    let recurse = module.declare_func("recurse", sig.clone(), Linkage::Local, Visibility::Default);
    let sig_id = module.add_sig(sig.clone());
    let mut builder = FunctionBuilder::new(&sig);
    let params = builder.block_params(builder.entry_block()).to_vec();
    let (depth, acc) = (params[0], params[1]);
    let slot = builder.create_slot(16, 8);
    let local = builder.stack_addr(slot, 0);
    builder.store(MemFlags::aligned(8), acc, local, 0);
    let zero = builder.iconst(Type::I32, 0);
    let done = builder.icmp(IntCC::Eq, depth, zero);
    let base = builder.create_block();
    let step = builder.create_block();
    builder.brif(done, base, &[], step, &[]);
    begin(&mut builder, base);
    let seen = builder.load(Type::I64, MemFlags::aligned(8), local, 0);
    builder.ret(&[seen]);
    begin(&mut builder, step);
    let one = builder.iconst(Type::I32, 1);
    let less = builder.binary(BinaryOp::Isub, depth, one);
    let seen = builder.load(Type::I64, MemFlags::aligned(8), local, 0);
    let factor = builder.iconst(Type::I64, 31);
    let scaled = builder.binary(BinaryOp::Imul, seen, factor);
    let wide = builder.cast(CastOp::Zext, Type::I64, depth);
    let next = builder.binary(BinaryOp::Iadd, scaled, wide);
    let inner = builder.call(recurse, &[less, next], &[Type::I64])[0];
    if shape.chance(500) {
        builder.ret(&[inner]);
    } else {
        let mixed = builder.binary(BinaryOp::Bxor, inner, seen);
        builder.ret(&[mixed]);
    }
    module.funcs[recurse.index()].body = Some(builder.finish());
    (recurse, sig_id)
}

fn declare_leaf(module: &mut Module, shape: &mut Prng) -> FuncId {
    let params: Vec<Type> = (0..shape.between(2, LEAF_PARAMS_MAX))
        .map(|_| *shape.pick(&[Type::I32, Type::I64]))
        .collect();
    let sig = Signature::new(&params, &[Type::I64]);
    let leaf = module.declare_func("leaf", sig.clone(), Linkage::Export, Visibility::Default);
    let mut builder = FunctionBuilder::new(&sig);
    let mut values = builder.block_params(builder.entry_block()).to_vec();
    let profile = shape.below(3);
    let locals: Vec<Value> = if profile == 0 {
        Vec::new()
    } else {
        (0..shape.between(1, LEAF_LOCALS_MAX))
            .map(|index| {
                let slot = builder.create_slot(8, 8);
                let addr = builder.stack_addr(slot, 0);
                let value = values[index as usize % values.len()];
                let wide = leaf_cast(&mut builder, value, Type::I64);
                builder.store(MemFlags::aligned(8), wide, addr, 0);
                addr
            })
            .collect()
    };
    let params = values.len();
    let looped = (profile == 2).then(|| {
        let header = builder.create_block();
        let index = builder.append_block_param(header, Type::I64);
        let body = builder.create_block();
        let exit = builder.create_block();
        let first = leaf_cast(&mut builder, values[0], Type::I64);
        let mask = builder.iconst(Type::I64, LEAF_TRIPS_MASK);
        let trips = builder.binary(BinaryOp::Band, first, mask);
        let zero = builder.iconst(Type::I64, 0);
        builder.jump(header, &[zero]);
        builder.switch_to_block(header);
        let more = builder.icmp(IntCC::Ult, index, trips);
        builder.brif(more, body, &[], exit, &[]);
        begin(&mut builder, body);
        values.push(index);
        (header, index, exit)
    });
    for _ in 0..shape.between(8, LEAF_STEPS_MAX) {
        let ty = *shape.pick(&[Type::I32, Type::I64]);
        let pick = values[shape.index(values.len())];
        let a = if locals.is_empty() || shape.chance(500) {
            leaf_cast(&mut builder, pick, ty)
        } else {
            builder.load(ty, MemFlags::aligned(ty.bytes()), locals[shape.index(locals.len())], 0)
        };
        let pick = values[shape.index(values.len())];
        let b = if shape.chance(300) {
            builder.iconst(ty, u128::from(shape.below(1 << 16)))
        } else {
            leaf_cast(&mut builder, pick, ty)
        };
        let made = match shape.below(10) {
            op @ 0..=5 => builder.binary(INT_OPS[op as usize], a, b),
            6 => {
                let op = *shape.pick(&[BinaryOp::Ishl, BinaryOp::Ushr, BinaryOp::Sshr]);
                let amount = builder.iconst(ty, u128::from(shape.below(u64::from(ty.bits()))));
                builder.binary(op, a, amount)
            }
            7 => builder.unary(UnaryOp::Ineg, a),
            8 => builder.unary(UnaryOp::Bnot, a),
            _ => {
                if ty == Type::I32 {
                    let op = if shape.chance(500) { CastOp::Sext } else { CastOp::Zext };
                    builder.cast(op, Type::I64, a)
                } else {
                    builder.cast(CastOp::Trunc, Type::I32, a)
                }
            }
        };
        if !locals.is_empty() && shape.chance(600) {
            let local = locals[shape.index(locals.len())];
            let bytes = builder.body.value_type(made).bytes();
            builder.store(MemFlags::aligned(bytes), made, local, 0);
        }
        if looped.is_none() {
            values.push(made);
        }
    }
    if let Some((header, index, exit)) = looped {
        let one = builder.iconst(Type::I64, 1);
        let next = builder.binary(BinaryOp::Iadd, index, one);
        builder.jump(header, &[next]);
        builder.seal_block(header);
        begin(&mut builder, exit);
        values.truncate(params);
    }
    let mut result = builder.iconst(Type::I64, 0);
    for local in &locals {
        let seen = builder.load(Type::I64, MemFlags::aligned(8), *local, 0);
        result = builder.binary(BinaryOp::Bxor, result, seen);
    }
    let tail = values.len().saturating_sub(6);
    for value in values[tail..].iter().copied() {
        let wide = leaf_cast(&mut builder, value, Type::I64);
        result = builder.binary(BinaryOp::Iadd, result, wide);
    }
    builder.ret(&[result]);
    module.funcs[leaf.index()].body = Some(builder.finish());
    leaf
}

fn leaf_cast(builder: &mut FunctionBuilder, value: Value, ty: Type) -> Value {
    match (builder.body.value_type(value), ty) {
        (Type::I32, Type::I64) => builder.cast(CastOp::Zext, Type::I64, value),
        (Type::I64, Type::I32) => builder.cast(CastOp::Trunc, Type::I32, value),
        _ => value,
    }
}

impl FunctionGen<'_> {
    fn compare_operand(&mut self, builder: &mut FunctionBuilder, length: u64) -> Value {
        let offset = i32::try_from(self.shape.below(u64::from(SLOT_BYTES) - length + 1)).expect("small");
        if self.region_count() > 0 && self.shape.chance(600) {
            let region = self.shape.index(self.region_count());
            return self.region_addr(builder, region, offset);
        }
        let common = *self.shape.pick(&SCAN_BYTES);
        let (slot, _) = self.scan_buffer(builder, common, common, 1);
        builder.stack_addr(slot, offset)
    }

    pub(super) fn libc_compare(&mut self, builder: &mut FunctionBuilder) {
        let libc = self.libc.expect("weighted 0 without imports");
        let variable = self.shape.chance(100);
        let length = if variable {
            VARIABLE_LENGTH_BYTES_MAX
        } else {
            *self.shape.pick(&COMPARE_BYTES)
        };
        let a = self.compare_operand(builder, length);
        let b = if self.shape.chance(300) {
            a
        } else {
            self.compare_operand(builder, length)
        };
        let count = if variable {
            let masked = self.masked(builder, Type::I64, VARIABLE_LENGTH_BYTES_MAX);
            builder.cast(CastOp::Bitcast, Type::Ptr, masked)
        } else if self.shape.chance(300) {
            let wide = builder.iconst(Type::I64, u128::from(length));
            builder.cast(CastOp::Bitcast, Type::Ptr, wide)
        } else {
            builder.iconst(Type::Ptr, u128::from(length))
        };
        let ordered = self.shape.chance(600);
        let callee = if ordered { libc.memcmp } else { libc.bcmp };
        let order = builder.call(callee, &[a, b, count], &[Type::I32])[0];
        let zero = builder.iconst(Type::I32, 0);
        let seen = match self.shape.below(if ordered { 8 } else { 5 }) {
            0 => {
                let cc = *self.shape.pick(&[IntCC::Eq, IntCC::Ne]);
                builder.icmp(cc, order, zero)
            }
            1 => {
                let x = self.shape_value(builder, Type::I64);
                let y = self.shape_value(builder, Type::I64);
                builder.select(order, x, y)
            }
            2 => {
                let differs = builder.create_block();
                let join = builder.create_block();
                let seen = builder.append_block_param(join, Type::I64);
                let x = self.shape_value(builder, Type::I64);
                let y = self.shape_value(builder, Type::I64);
                builder.brif(order, differs, &[], join, &[x]);
                begin(builder, differs);
                builder.jump(join, &[y]);
                begin(builder, join);
                seen
            }
            3 => {
                let twice = builder.binary(BinaryOp::Band, order, order);
                builder.icmp(IntCC::Ne, twice, zero)
            }
            4 => {
                let next = builder.create_block();
                let carried = builder.append_block_param(next, Type::I32);
                builder.jump(next, &[order]);
                begin(builder, next);
                builder.icmp(IntCC::Eq, carried, zero)
            }
            5 => {
                let cc = *self.shape.pick(&[IntCC::Slt, IntCC::Sgt, IntCC::Sle, IntCC::Sge]);
                builder.icmp(cc, order, zero)
            }
            6 => {
                let less = builder.icmp(IntCC::Slt, order, zero);
                self.pool.push(less);
                builder.icmp(IntCC::Eq, order, zero)
            }
            _ => {
                let amount = builder.iconst(Type::I32, 31);
                builder.binary(BinaryOp::Sshr, order, amount)
            }
        };
        self.pool.push(seen);
    }

    pub(super) fn heap(&mut self, builder: &mut FunctionBuilder) {
        let libc = self.libc.expect("weighted 0 without imports");
        let size = *self.shape.pick(&HEAP_BYTES);
        let used = size.min(u64::from(SLOT_BYTES));
        let zeroed = self.shape.chance(400);
        let block = if zeroed {
            let (count, element) = if size.is_multiple_of(8) && self.shape.chance(500) {
                (size / 8, 8)
            } else {
                (1, size)
            };
            let count = builder.iconst(Type::I64, u128::from(count));
            let element = builder.iconst(Type::I64, u128::from(element));
            builder.call(libc.calloc, &[count, element], &[Type::Ptr])[0]
        } else {
            let size = builder.iconst(Type::I64, u128::from(size));
            builder.call(libc.malloc, &[size], &[Type::Ptr])[0]
        };
        if !zeroed || self.shape.chance(400) {
            let byte = self.shape_value(builder, Type::I8);
            let length = builder.iconst(Type::I64, u128::from(used));
            builder.memset(block, byte, length);
        }
        let mut through = block;
        let mut volatile = false;
        match self.shape.below(8) {
            0 => {
                let null = builder.iconst(Type::Ptr, 0);
                let is_null = builder.icmp(IntCC::Eq, block, null);
                self.pool.push(is_null);
            }
            1 => {
                let cond = self.shape_condition(builder);
                let sentinel = builder.iconst(Type::Ptr, 8);
                let either = builder.select(cond, block, sentinel);
                let dangling = builder.icmp(IntCC::Eq, either, sentinel);
                self.pool.push(dangling);
            }
            2 => {
                let near = builder.iconst(Type::Ptr, u128::from(self.shape.below(used)));
                let far = builder.iconst(Type::Ptr, u128::from(self.shape.below(used)));
                let near = builder.binary(BinaryOp::Iadd, block, near);
                let far = builder.binary(BinaryOp::Iadd, block, far);
                let distance = builder.binary(BinaryOp::Isub, far, near);
                let distance = builder.cast(CastOp::Bitcast, Type::I64, distance);
                self.pool.push(distance);
            }
            3 => {
                let holder = builder.create_slot(8, 8);
                let addr = builder.stack_addr(holder, 0);
                builder.store(MemFlags::aligned(8), block, addr, 0);
                through = builder.load(Type::Ptr, MemFlags::aligned(8), addr, 0);
            }
            4 => {
                let cell = builder.data_addr(self.cell, 0);
                builder.store(MemFlags::aligned(8), block, cell, 0);
            }
            5 => volatile = true,
            _ => {}
        }
        for _ in 0..self.shape.between(1, 3) {
            let ty = *self.shape.pick(&REGISTER_INTS);
            let bytes = ty.bytes();
            let offset = self.shape.below(used / u64::from(bytes)) * u64::from(bytes);
            let (addr, offset) = if self.shape.chance(500) {
                let delta = builder.iconst(Type::Ptr, u128::from(offset));
                (builder.binary(BinaryOp::Iadd, through, delta), 0)
            } else {
                (through, i32::try_from(offset).expect("small"))
            };
            if self.shape.chance(600) {
                let value = self.shape_value(builder, ty);
                builder.store(MemFlags::aligned(bytes), value, addr, offset);
            }
            let flags = MemFlags {
                volatile,
                ..MemFlags::aligned(bytes)
            };
            let loaded = builder.load(ty, flags, addr, offset);
            self.pool.push(loaded);
        }
        if !self.slots.is_empty() && self.shape.chance(400) {
            let slot = self.slots[self.shape.index(self.slots.len())];
            let addr = builder.stack_addr(slot, 0);
            let length = builder.iconst(Type::I64, u128::from(used.min(32)));
            let (dst, src) = swap_if(self.shape.chance(500), block, addr);
            builder.memcpy(dst, src, length);
        }
        builder.call(libc.free, &[block], &[]);
    }

    fn recurse_args(&mut self, builder: &mut FunctionBuilder) -> [Value; 2] {
        let depth = self.masked(builder, Type::I32, RECURSION_DEPTH_MAX);
        [depth, self.shape_value(builder, Type::I64)]
    }

    pub(super) fn const_load(&mut self, builder: &mut FunctionBuilder) {
        let helpers = self.helpers.expect("shape modules declare helpers");
        let base = builder.data_addr(helpers.constants, 0);
        let made = match self.shape.below(5) {
            0 => {
                let target = builder.load(Type::Ptr, MemFlags::aligned(8), base, 0);
                let args = self.recurse_args(builder);
                builder.call_indirect(helpers.recurse_sig, target, &args, &[Type::I64])[0]
            }
            1 => {
                let at = *self.shape.pick(&[8, 16]);
                let target = builder.load(Type::Ptr, MemFlags::aligned(8), base, at);
                builder.load(Type::I64, MemFlags::aligned(8), target, 0)
            }
            _ => {
                let ty = *self.shape.pick(&REGISTER_INTS);
                let bytes = ty.bytes();
                let room = (u64::from(DATA_BYTES) - CONST_DATA_RELOC_BYTES) / u64::from(bytes);
                let offset = CONST_DATA_RELOC_BYTES + self.shape.below(room) * u64::from(bytes);
                let offset = i32::try_from(offset).expect("small");
                if self.shape.chance(500) {
                    let addr = builder.data_addr(helpers.constants, offset);
                    builder.load(ty, MemFlags::aligned(bytes), addr, 0)
                } else {
                    builder.load(ty, MemFlags::aligned(1), base, offset)
                }
            }
        };
        self.pool.push(made);
    }

    pub(super) fn record_call(&mut self, builder: &mut FunctionBuilder) {
        let helpers = self.helpers.expect("shape modules declare helpers");
        let bytes = RECORD_FIELDS * 8;
        let temporary = builder.create_slot(bytes, 8);
        let out = builder.stack_addr(temporary, 0);
        let x = self.shape_value(builder, Type::I64);
        let y = self.shape_value(builder, Type::I64);
        let callee = if self.shape.chance(500) { helpers.forward } else { helpers.record };
        builder.call(callee, &[out, x, y], &[]);
        let destination = builder.create_slot(SLOT_BYTES, 8);
        let offset = *self.shape.pick(&[0i32, 8, 32]);
        let target = builder.stack_addr(destination, offset);
        let length = builder.iconst(Type::I64, u128::from(bytes));
        match self.shape.below(4) {
            0 => {
                for at in (0..).step_by(8).take(RECORD_FIELDS as usize) {
                    let value = builder.load(Type::I64, MemFlags::aligned(8), out, at);
                    builder.store(MemFlags::aligned(8), value, target, at);
                }
            }
            1 => {
                builder.memcpy(target, out, length);
                let cell = builder.data_addr(self.cell, 0);
                let volatile = MemFlags {
                    volatile: true,
                    ..MemFlags::aligned(8)
                };
                builder.store(volatile, target, cell, 0);
            }
            _ => builder.memcpy(target, out, length),
        }
        for at in (offset..).step_by(8).take(RECORD_FIELDS as usize) {
            if self.shape.chance(700) {
                let base = builder.stack_addr(destination, 0);
                let seen = builder.load(Type::I64, MemFlags::aligned(8), base, at);
                self.pool.push(seen);
            }
        }
    }
}
