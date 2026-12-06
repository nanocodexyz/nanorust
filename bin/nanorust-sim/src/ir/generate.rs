use nanorust_ir::{
    BinaryOp, Block, CastOp, Data, DataId, DataInit, FloatCC, FuncId, FunctionBuilder, IntCC, Linkage, MemFlags, Module, OverflowOp, SigId,
    Signature, StackSlot, Type, UnaryOp, Value, Visibility,
};
use nanorust_sim_core::Prng;

pub const FUNCTIONS_MAX: u64 = 5;
pub const PARAMS_MAX: u64 = 9;
pub const DATAS_MAX: u64 = 2;
pub const DATA_BYTES: u32 = 64;
pub const REGION_DEPTH_MAX: u32 = 3;
pub const INSTS_PER_REGION_MAX: u64 = 12;
pub const LOOP_ITERATIONS_MAX: u64 = 6;
pub const SLOTS_MAX: u64 = 3;
pub const SLOT_BYTES: u32 = 64;
pub const MERGE_PARAMS_MAX: u64 = 3;
pub const CALLS_PER_FUNCTION_MAX: u32 = 3;
pub const LOOP_MULTIPLIER_MAX: u64 = 64;
pub const FUNCTION_COST_MAX: u64 = 40_000;

pub const SCALARS: [Type; 7] = [Type::I8, Type::I16, Type::I32, Type::I64, Type::I128, Type::F32, Type::F64];
pub const ABI_SCALARS: [Type; 6] = [Type::I8, Type::I16, Type::I32, Type::I64, Type::F32, Type::F64];

pub struct Generated {
    pub module: Module,
    pub exports: Vec<FuncId>,
}

#[derive(Clone, Copy)]
struct Features {
    wide: bool,
    floats: bool,
    rounding: bool,
    frem: bool,
}

impl Features {
    fn scalars(self) -> Vec<Type> {
        SCALARS
            .iter()
            .copied()
            .filter(|ty| (self.wide || *ty != Type::I128) && (self.floats || !ty.is_float()))
            .collect()
    }

    fn abi_scalars(self) -> Vec<Type> {
        ABI_SCALARS.iter().copied().filter(|ty| self.floats || !ty.is_float()).collect()
    }
}

struct FunctionGen<'a> {
    features: Features,
    scalars: Vec<Type>,
    prng: &'a mut Prng,
    pool: Vec<Value>,
    slots: Vec<StackSlot>,
    callees: &'a [(FuncId, Signature, u64, SigId)],
    datas: Vec<DataId>,
    calls: u32,
    multiplier: u64,
    cost: u64,
    tiny: bool,
}

pub fn generate(seed: u64) -> Generated {
    let mut prng = Prng::new(seed);
    let features = Features {
        wide: prng.chance(500),
        floats: prng.chance(700),
        rounding: prng.chance(500),
        frem: prng.chance(500),
    };
    let scalars = features.scalars();
    let abi_scalars = features.abi_scalars();
    let mut module = Module::new();
    let count = prng.between(1, FUNCTIONS_MAX);
    let mut declared: Vec<(FuncId, Signature, u64, SigId)> = Vec::new();
    let mut datas = Vec::new();
    for index in 0..prng.between(0, DATAS_MAX) {
        let bytes: Vec<u8> = (0..DATA_BYTES).map(|_| prng.next_u64() as u8).collect();
        datas.push(module.declare_data(Data {
            name: format!("d{index}"),
            linkage: Linkage::Local,
            visibility: Visibility::Default,
            align: 16,
            mutable: true,
            tls: false,
            section: None,
            init: Some(DataInit::Bytes { bytes, relocs: Vec::new() }),
        }));
    }
    let mut exports = Vec::new();
    for index in 0..count {
        let export = index + 1 == count || prng.chance(400);
        let tiny = !export && prng.chance(300);
        let palette: &[Type] = if export { &abi_scalars } else { &scalars };
        let params: Vec<Type> = (0..prng.between(0, PARAMS_MAX)).map(|_| *prng.pick(palette)).collect();
        let returns: Vec<Type> = if export {
            vec![*prng.pick(palette)]
        } else {
            (0..prng.between(1, 2)).map(|_| *prng.pick(palette)).collect()
        };
        let sig = Signature::new(&params, &returns);
        let linkage = if export { Linkage::Export } else { Linkage::Local };
        let id = module.declare_func(&format!("f{index}"), sig.clone(), linkage, Visibility::Default);
        let sig_id = module.add_sig(sig.clone());
        let mut builder = FunctionBuilder::new(&sig);
        let entry = builder.entry_block();
        let pool: Vec<Value> = builder.block_params(entry).to_vec();
        let mut function = FunctionGen {
            features,
            scalars: scalars.clone(),
            prng: &mut prng,
            pool,
            slots: Vec::new(),
            callees: &declared,
            datas: datas.clone(),
            calls: 0,
            multiplier: 1,
            cost: 0,
            tiny,
        };
        let slots = function.prng.between(0, SLOTS_MAX);
        for _ in 0..slots {
            let slot = builder.create_slot(SLOT_BYTES, 16);
            function.slots.push(slot);
        }
        for slot in function.slots.clone() {
            let zero = builder.iconst(Type::I64, 0);
            for offset in (0..SLOT_BYTES).step_by(8) {
                let addr = builder.stack_addr(slot, 0);
                builder.store(MemFlags::aligned(8), zero, addr, i32::try_from(offset).expect("small"));
            }
        }
        function.region(&mut builder, 0);
        let mut observed = function.pool.clone();
        for slot in function.slots.clone() {
            for offset in (0..SLOT_BYTES).step_by(8) {
                let addr = builder.stack_addr(slot, 0);
                observed.push(builder.load(Type::I64, MemFlags::aligned(8), addr, i32::try_from(offset).expect("small")));
            }
        }
        let folded = function.fold(&mut builder, &observed);
        let first = function.narrow(&mut builder, folded, returns[0]);
        let mut values = vec![first];
        values.extend(returns[1..].iter().map(|ty| function.value(&mut builder, *ty)));
        builder.ret(&values);
        let cost = function.cost + 1;
        module.funcs[id.index()].body = Some(builder.finish());
        declared.push((id, sig, cost, sig_id));
        if export {
            exports.push(id);
        }
    }
    Generated { module, exports }
}

pub fn arguments(prng: &mut Prng, params: &[Type]) -> Vec<u128> {
    params.iter().map(|ty| scalar_bits(prng, *ty)).collect()
}

pub fn scalar_bits(prng: &mut Prng, ty: Type) -> u128 {
    match ty {
        Type::F32 => u128::from((float_value(prng) as f32).to_bits()),
        Type::F64 => u128::from(float_value(prng).to_bits()),
        _ => {
            let raw = match prng.weighted(&[4, 4, 2, 2, 4]) {
                0 => u128::from(prng.below(4)),
                1 => u128::from(prng.below(1000)),
                2 => u128::MAX,
                3 => 1u128 << (ty.bits() - 1),
                _ => u128::from(prng.next_u64()) | (u128::from(prng.next_u64()) << 64),
            };
            raw & ty.mask()
        }
    }
}

fn float_value(prng: &mut Prng) -> f64 {
    match prng.weighted(&[3, 2, 1, 1, 1, 4]) {
        0 => prng.below(10) as f64,
        1 => -(prng.below(1000) as f64) / 8.0,
        2 => -0.0,
        3 => f64::INFINITY,
        4 => f64::MIN_POSITIVE,
        _ => (prng.next_u64() >> 11) as f64 / 1e6 - 4e6,
    }
}

impl FunctionGen<'_> {
    fn of_type(&self, builder: &FunctionBuilder, ty: Type) -> Vec<Value> {
        self.pool
            .iter()
            .copied()
            .filter(|value| builder.body.value_type(*value) == ty)
            .collect()
    }

    fn constant(&mut self, builder: &mut FunctionBuilder, ty: Type) -> Value {
        match ty {
            Type::F32 => {
                let value = float_value(self.prng) as f32;
                builder.f32const(value)
            }
            Type::F64 => {
                let value = float_value(self.prng);
                builder.f64const(value)
            }
            _ => {
                let bits = scalar_bits(self.prng, ty);
                builder.iconst(ty, bits)
            }
        }
    }

    fn value(&mut self, builder: &mut FunctionBuilder, ty: Type) -> Value {
        let candidates = self.of_type(builder, ty);
        if candidates.is_empty() || self.prng.chance(150) {
            let value = self.constant(builder, ty);
            self.pool.push(value);
            return value;
        }
        candidates[self.prng.index(candidates.len())]
    }

    fn canonical(&mut self, builder: &mut FunctionBuilder, value: Value) -> Value {
        let ty = builder.body.value_type(value);
        let unordered = builder.fcmp(FloatCC::Uno, value, value);
        let nan = if ty == Type::F32 {
            builder.fconst(Type::F32, 0x7fc0_0000)
        } else {
            builder.fconst(Type::F64, 0x7ff8_0000_0000_0000)
        };
        builder.select(unordered, nan, value)
    }

    fn nonzero(&mut self, builder: &mut FunctionBuilder, ty: Type) -> Value {
        let raw = self.value(builder, ty);
        let one = builder.iconst(ty, 1);
        let shifted = builder.binary(BinaryOp::Ushr, raw, one);
        builder.binary(BinaryOp::Bor, shifted, one)
    }

    fn scalar(&mut self) -> Type {
        self.scalars[self.prng.index(self.scalars.len())]
    }

    fn int_type(&mut self) -> Type {
        let ints: Vec<Type> = self.scalars.iter().copied().filter(|ty| ty.is_int()).collect();
        ints[self.prng.index(ints.len())]
    }

    fn fold(&mut self, builder: &mut FunctionBuilder, values: &[Value]) -> Value {
        let mut acc = builder.iconst(Type::I64, 0x9e37_79b9_7f4a_7c15);
        let seven = builder.iconst(Type::I64, 7);
        for value in values {
            let wide = self.widen(builder, *value);
            let rotated = builder.binary(BinaryOp::Rotl, acc, seven);
            acc = builder.binary(BinaryOp::Bxor, rotated, wide);
        }
        acc
    }

    fn widen(&mut self, builder: &mut FunctionBuilder, value: Value) -> Value {
        match builder.body.value_type(value) {
            Type::I64 => value,
            Type::I8 | Type::I16 | Type::I32 => builder.cast(CastOp::Zext, Type::I64, value),
            Type::I128 => {
                let low = builder.cast(CastOp::Trunc, Type::I64, value);
                let shift = builder.iconst(Type::I128, 64);
                let high = builder.binary(BinaryOp::Ushr, value, shift);
                let high = builder.cast(CastOp::Trunc, Type::I64, high);
                builder.binary(BinaryOp::Bxor, low, high)
            }
            Type::F64 => {
                let canonical = self.canonical(builder, value);
                builder.cast(CastOp::Bitcast, Type::I64, canonical)
            }
            Type::F32 => {
                let canonical = self.canonical(builder, value);
                let bits = builder.cast(CastOp::Bitcast, Type::I32, canonical);
                builder.cast(CastOp::Zext, Type::I64, bits)
            }
            Type::V128 => {
                let wide = builder.cast(CastOp::Bitcast, Type::I128, value);
                self.widen(builder, wide)
            }
            Type::Ptr => unreachable!("pointers stay out of the pool"),
        }
    }

    fn narrow(&mut self, builder: &mut FunctionBuilder, value: Value, ty: Type) -> Value {
        match ty {
            Type::I64 => value,
            Type::I8 | Type::I16 | Type::I32 => builder.cast(CastOp::Trunc, ty, value),
            Type::I128 => builder.cast(CastOp::Zext, ty, value),
            Type::V128 => {
                let wide = builder.cast(CastOp::Zext, Type::I128, value);
                builder.cast(CastOp::Bitcast, Type::V128, wide)
            }
            Type::F64 => {
                let float = builder.cast(CastOp::Bitcast, Type::F64, value);
                self.canonical(builder, float)
            }
            Type::F32 => {
                let bits = builder.cast(CastOp::Trunc, Type::I32, value);
                let float = builder.cast(CastOp::Bitcast, Type::F32, bits);
                self.canonical(builder, float)
            }
            Type::Ptr => unreachable!("no pointer results"),
        }
    }

    fn condition(&mut self, builder: &mut FunctionBuilder) -> Value {
        let flags = self.of_type(builder, Type::I8);
        if !flags.is_empty() && self.prng.chance(250) {
            return flags[self.prng.index(flags.len())];
        }
        let ty = self.scalar();
        let a = self.value(builder, ty);
        let b = self.value(builder, ty);
        if ty.is_float() {
            let cond = *self.prng.pick(FloatCC::ALL);
            builder.fcmp(cond, a, b)
        } else {
            let cond = *self.prng.pick(IntCC::ALL);
            builder.icmp(cond, a, b)
        }
    }

    fn region_count(&self) -> usize {
        self.slots.len() + self.datas.len()
    }

    fn region_addr(&mut self, builder: &mut FunctionBuilder, region: usize, offset: i32) -> Value {
        if region < self.slots.len() {
            builder.stack_addr(self.slots[region], offset)
        } else {
            builder.data_addr(self.datas[region - self.slots.len()], offset)
        }
    }

    fn inst(&mut self, builder: &mut FunctionBuilder) {
        self.cost += self.multiplier;
        let ty = self.scalar();
        let memory = if self.region_count() == 0 { 0 } else { 3 };
        let calls = if self.callees.is_empty() || self.calls >= CALLS_PER_FUNCTION_MAX {
            0
        } else {
            2
        };
        let made = match self
            .prng
            .weighted(&[12, 5, 3, 4, 3, 6, memory, memory, calls, 2, calls, memory, memory])
        {
            0 => self.binary(builder, ty),
            1 => self.unary(builder, ty),
            2 => {
                if ty.is_float() {
                    return;
                }
                let op = *self.prng.pick(OverflowOp::ALL);
                let a = self.value(builder, ty);
                let b = self.value(builder, ty);
                let (value, flag) = builder.overflow(op, a, b);
                self.pool.push(flag);
                value
            }
            3 => {
                let cond = self.condition(builder);
                self.pool.push(cond);
                cond
            }
            4 => {
                let cond = self.condition(builder);
                let a = self.value(builder, ty);
                let b = self.value(builder, ty);
                builder.select(cond, a, b)
            }
            5 => self.cast(builder, ty),
            6 => {
                let region = self.prng.index(self.region_count());
                let bytes = ty.bytes();
                let offset = self.prng.below(u64::from(SLOT_BYTES / bytes)) as u32 * bytes;
                let value = self.value(builder, ty);
                let value = if ty.is_float() { self.canonical(builder, value) } else { value };
                let addr = self.region_addr(builder, region, 0);
                builder.store(MemFlags::aligned(bytes), value, addr, i32::try_from(offset).expect("small"));
                return;
            }
            7 => {
                let region = self.prng.index(self.region_count());
                let bytes = ty.bytes();
                let offset = self.prng.below(u64::from(SLOT_BYTES / bytes)) as u32 * bytes;
                let addr = self.region_addr(builder, region, 0);
                let loaded = builder.load(ty, MemFlags::aligned(bytes), addr, i32::try_from(offset).expect("small"));
                if ty.is_float() { self.canonical(builder, loaded) } else { loaded }
            }
            8 | 10 => {
                let (callee, sig, cost, sig_id) = self.callees[self.prng.index(self.callees.len())].clone();
                if self.cost + self.multiplier * cost > FUNCTION_COST_MAX {
                    return;
                }
                self.cost += self.multiplier * cost;
                let args: Vec<Value> = sig.param_types().iter().map(|ty| self.value(builder, *ty)).collect();
                let results = if self.prng.chance(300) {
                    let target = builder.func_addr(callee);
                    builder.call_indirect(sig_id, target, &args, &sig.return_types())
                } else {
                    builder.call(callee, &args, &sig.return_types())
                };
                self.calls += 1;
                self.pool.extend(results);
                return;
            }
            12 => {
                let region = self.prng.index(self.region_count());
                let bytes = ty.bytes();
                let offset = self.prng.below(u64::from(SLOT_BYTES / bytes)) * u64::from(bytes);
                let base = self.region_addr(builder, region, 0);
                let delta = builder.iconst(Type::Ptr, u128::from(offset));
                let addr = builder.binary(BinaryOp::Iadd, base, delta);
                let value = self.value(builder, ty);
                let value = if ty.is_float() { self.canonical(builder, value) } else { value };
                builder.store(MemFlags::aligned(bytes), value, addr, 0);
                let again = builder.iconst(Type::Ptr, u128::from(offset));
                let other = builder.binary(BinaryOp::Iadd, base, again);
                builder.load(ty, MemFlags::aligned(bytes), other, 0)
            }
            11 => {
                let destination = self.prng.index(self.region_count());
                let source = self.prng.index(self.region_count());
                let length = self.prng.between(0, u64::from(SLOT_BYTES / 2));
                let start = self.prng.below(u64::from(SLOT_BYTES) - length);
                let dst = self.region_addr(builder, destination, i32::try_from(start).expect("small"));
                let len = builder.iconst(Type::I64, u128::from(length));
                match self.prng.below(3) {
                    0 => {
                        let byte = self.value(builder, Type::I8);
                        builder.memset(dst, byte, len);
                    }
                    1 if destination != source => {
                        let src = self.region_addr(builder, source, 0);
                        builder.memcpy(dst, src, len);
                    }
                    _ => {
                        let src = self.region_addr(builder, source, 0);
                        builder.memmove(dst, src, len);
                    }
                }
                return;
            }
            _ => self.constant(builder, ty),
        };
        self.pool.push(made);
    }

    fn binary(&mut self, builder: &mut FunctionBuilder, ty: Type) -> Value {
        let a = self.value(builder, ty);
        if ty.is_float() {
            let mut ops = vec![
                BinaryOp::Fadd,
                BinaryOp::Fsub,
                BinaryOp::Fmul,
                BinaryOp::Fdiv,
                BinaryOp::Fmin,
                BinaryOp::Fmax,
                BinaryOp::Fcopysign,
            ];
            if self.features.frem {
                ops.push(BinaryOp::Frem);
            }
            let op = ops[self.prng.index(ops.len())];
            let b = self.value(builder, ty);
            return match op {
                BinaryOp::Fmin | BinaryOp::Fmax => {
                    let r = builder.binary(op, a, b);
                    let zero = if ty == Type::F32 {
                        builder.f32const(0.0)
                    } else {
                        builder.f64const(0.0)
                    };
                    builder.binary(BinaryOp::Fadd, r, zero)
                }
                BinaryOp::Fcopysign => {
                    let sign = self.canonical(builder, b);
                    builder.binary(op, a, sign)
                }
                _ => builder.binary(op, a, b),
            };
        }
        let op = *self.prng.pick(&[
            BinaryOp::Iadd,
            BinaryOp::Isub,
            BinaryOp::Imul,
            BinaryOp::Umulhi,
            BinaryOp::Smulhi,
            BinaryOp::Udiv,
            BinaryOp::Sdiv,
            BinaryOp::Urem,
            BinaryOp::Srem,
            BinaryOp::Band,
            BinaryOp::Bor,
            BinaryOp::Bxor,
            BinaryOp::Ishl,
            BinaryOp::Ushr,
            BinaryOp::Sshr,
            BinaryOp::Rotl,
            BinaryOp::Rotr,
        ]);
        let b = match op {
            BinaryOp::Udiv | BinaryOp::Sdiv | BinaryOp::Urem | BinaryOp::Srem => self.nonzero(builder, ty),
            _ => self.value(builder, ty),
        };
        builder.binary(op, a, b)
    }

    fn unary(&mut self, builder: &mut FunctionBuilder, ty: Type) -> Value {
        let a = self.value(builder, ty);
        let op = if ty.is_float() {
            let mut ops = vec![UnaryOp::Fneg, UnaryOp::Fabs, UnaryOp::Sqrt];
            if self.features.rounding {
                ops.extend([UnaryOp::Floor, UnaryOp::Ceil, UnaryOp::Ftrunc, UnaryOp::Nearest]);
            }
            ops[self.prng.index(ops.len())]
        } else {
            *self.prng.pick(&[
                UnaryOp::Ineg,
                UnaryOp::Bnot,
                UnaryOp::Clz,
                UnaryOp::Ctz,
                UnaryOp::Popcnt,
                UnaryOp::Bswap,
                UnaryOp::Bitrev,
            ])
        };
        if op == UnaryOp::Bswap && ty == Type::I8 {
            return builder.unary(UnaryOp::Bnot, a);
        }
        builder.unary(op, a)
    }

    fn cast(&mut self, builder: &mut FunctionBuilder, to: Type) -> Value {
        let from = self.scalar();
        let value = self.value(builder, from);
        match (from.is_float(), to.is_float()) {
            (false, false) => {
                if from.bits() < to.bits() {
                    let op = if self.prng.chance(500) { CastOp::Zext } else { CastOp::Sext };
                    builder.cast(op, to, value)
                } else if from.bits() > to.bits() {
                    builder.cast(CastOp::Trunc, to, value)
                } else {
                    value
                }
            }
            (true, true) => {
                if from == to {
                    value
                } else if from == Type::F32 {
                    builder.cast(CastOp::Fpromote, to, value)
                } else {
                    builder.cast(CastOp::Fdemote, to, value)
                }
            }
            (true, false) => {
                if from.bits() == to.bits() && self.prng.chance(300) {
                    let canonical = self.canonical(builder, value);
                    return builder.cast(CastOp::Bitcast, to, canonical);
                }
                let op = if self.prng.chance(500) { CastOp::FtoUSat } else { CastOp::FtoSSat };
                builder.cast(op, to, value)
            }
            (false, true) => {
                if from.bits() == to.bits() && self.prng.chance(300) {
                    let cast = builder.cast(CastOp::Bitcast, to, value);
                    return self.canonical(builder, cast);
                }
                let op = if self.prng.chance(500) { CastOp::UtoF } else { CastOp::StoF };
                builder.cast(op, to, value)
            }
        }
    }

    fn region(&mut self, builder: &mut FunctionBuilder, depth: u32) {
        let count = self.prng.between(1, if self.tiny { 4 } else { INSTS_PER_REGION_MAX });
        for _ in 0..count {
            let nested = if depth < REGION_DEPTH_MAX && !self.tiny { 1 } else { 0 };
            match self.prng.weighted(&[20, 2 * nested, 2 * nested, nested]) {
                0 => self.inst(builder),
                1 => self.diamond(builder, depth),
                2 => self.counted_loop(builder, depth),
                _ => self.switch(builder, depth),
            }
        }
    }

    fn merge_types(&mut self) -> Vec<Type> {
        (0..self.prng.between(0, MERGE_PARAMS_MAX)).map(|_| self.scalar()).collect()
    }

    fn values_for(&mut self, builder: &mut FunctionBuilder, types: &[Type]) -> Vec<Value> {
        types.iter().map(|ty| self.value(builder, *ty)).collect()
    }

    fn enter(&mut self, builder: &mut FunctionBuilder, block: Block, depth: u32, merge: Block, types: &[Type]) {
        let saved = self.pool.len();
        builder.switch_to_block(block);
        builder.seal_block(block);
        self.region(builder, depth + 1);
        let mut args = self.values_for(builder, &types[..types.len() - 1]);
        let created = self.pool[saved..].to_vec();
        args.push(self.fold(builder, &created));
        builder.jump(merge, &args);
        self.pool.truncate(saved);
    }

    fn open_merge(&mut self, builder: &mut FunctionBuilder, types: &[Type]) -> Block {
        let merge = builder.create_block();
        for ty in types {
            builder.append_block_param(merge, *ty);
        }
        merge
    }

    fn land(&mut self, builder: &mut FunctionBuilder, merge: Block, saved: usize) {
        builder.switch_to_block(merge);
        builder.seal_block(merge);
        self.pool.truncate(saved);
        self.pool.extend(builder.block_params(merge).to_vec());
    }

    fn diamond(&mut self, builder: &mut FunctionBuilder, depth: u32) {
        let mut types = self.merge_types();
        types.push(Type::I64);
        let cond = self.condition(builder);
        let saved = self.pool.len();
        let then_block = builder.create_block();
        let else_block = builder.create_block();
        let merge = self.open_merge(builder, &types);
        builder.brif(cond, then_block, &[], else_block, &[]);
        self.enter(builder, then_block, depth, merge, &types);
        self.enter(builder, else_block, depth, merge, &types);
        self.land(builder, merge, saved);
    }

    fn switch(&mut self, builder: &mut FunctionBuilder, depth: u32) {
        let mut types = self.merge_types();
        types.push(Type::I64);
        let ty = self.int_type();
        let scrutinee = self.value(builder, ty);
        let mask = builder.iconst(ty, 7);
        let arg = builder.binary(BinaryOp::Band, scrutinee, mask);
        let saved = self.pool.len();
        let count = self.prng.between(1, 4);
        let cases: Vec<(u128, Block)> = (0..count).map(|value| (u128::from(value), builder.create_block())).collect();
        let default = builder.create_block();
        let merge = self.open_merge(builder, &types);
        builder.switch(arg, &cases, default);
        for (_, block) in cases {
            self.enter(builder, block, depth, merge, &types);
        }
        self.enter(builder, default, depth, merge, &types);
        self.land(builder, merge, saved);
    }

    fn counted_loop(&mut self, builder: &mut FunctionBuilder, depth: u32) {
        let mut types = self.merge_types();
        types.push(Type::I64);
        let dynamic = self.prng.chance(400);
        let iterations = if dynamic { 7 } else { self.prng.between(0, LOOP_ITERATIONS_MAX) };
        if self.multiplier * (iterations + 1) > LOOP_MULTIPLIER_MAX {
            return;
        }
        let bound = if dynamic {
            let ty = self.int_type();
            let raw = self.value(builder, ty);
            let narrow = match ty.bits() {
                32 => raw,
                bits if bits > 32 => builder.cast(CastOp::Trunc, Type::I32, raw),
                _ => builder.cast(CastOp::Zext, Type::I32, raw),
            };
            let mask = builder.iconst(Type::I32, 7);
            Some(builder.binary(BinaryOp::Band, narrow, mask))
        } else {
            None
        };
        let saved = self.pool.len();
        let header = builder.create_block();
        let counter = builder.append_block_param(header, Type::I32);
        let carried: Vec<Value> = types.iter().map(|ty| builder.append_block_param(header, *ty)).collect();
        let body = builder.create_block();
        let exit = self.open_merge(builder, &types);
        let zero = builder.iconst(Type::I32, 0);
        let mut initial = vec![zero];
        initial.extend(self.values_for(builder, &types[..types.len() - 1]));
        let start = builder.iconst(Type::I64, 0);
        initial.push(start);
        builder.jump(header, &initial);
        builder.switch_to_block(header);
        let limit = match bound {
            Some(bound) => bound,
            None => builder.iconst(Type::I32, u128::from(iterations)),
        };
        let more = builder.icmp(IntCC::Ult, counter, limit);
        builder.brif(more, body, &[], exit, &carried);
        builder.switch_to_block(body);
        builder.seal_block(body);
        self.pool.push(counter);
        self.pool.extend(carried.iter().copied());
        let outer = self.multiplier;
        self.multiplier = outer * (iterations + 1);
        self.region(builder, depth + 1);
        self.multiplier = outer;
        let one = builder.iconst(Type::I32, 1);
        let next = builder.binary(BinaryOp::Iadd, counter, one);
        let mut back = vec![next];
        back.extend(self.values_for(builder, &types[..types.len() - 1]));
        let created = self.pool[saved..].to_vec();
        back.push(self.fold(builder, &created));
        builder.jump(header, &back);
        builder.seal_block(header);
        self.land(builder, exit, saved);
    }
}
