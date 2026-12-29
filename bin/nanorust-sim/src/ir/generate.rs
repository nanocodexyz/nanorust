use nanorust_ir::{
    AbiParam, ArmOp, AtomicOrdering, BinaryOp, Block, Callee, CastOp, Data, DataId, DataInit, FloatCC, FuncId, FunctionBuilder, IntCC,
    Kernel, Lanes, Linkage, MemFlags, Module, OverflowOp, ParamKind, RmwOp, SigId, Signature, StackSlot, Type, UnaryOp, Value, VectorOp,
    VectorReduceOp, VectorShiftOp, Visibility, X86Op,
};
use nanorust_sim_core::Prng;

mod calls;
mod loops;
mod peepholes;
mod shapes;

use calls::{Helpers, LIBC_PER_MILLE, Libc, declare_helpers, declare_libc};
use shapes::{
    FLAT_HUGE_INSTS, FLAT_HUGE_PER_MILLE, FLAT_INSTS, FLAT_PER_MILLE, SHAPE_MODULE_PER_MILLE, SHAPE_PER_MILLE, SHAPE_SEED_SALT,
    VARIABLE_LENGTH_BYTES_MAX, VARIABLE_LENGTH_PER_MILLE, WIDE_ATOMIC_PER_MILLE, swap_if,
};

pub const FUNCTIONS_MAX: u64 = 5;
pub const ARM_SEED_SALT: u64 = 0x6172_6d6f_7073_0001;
pub const ARM_MODULE_PER_MILLE: u64 = 250;
pub const ARM_CONSTANT_OPERAND_PER_MILLE: u64 = 500;
pub const ARM_CONSTANT_OPERAND_MAX: u64 = 64;
pub const KERNEL_SEED_SALT: u64 = 0x6b65_726e_656c_0001;
pub const KERNEL_MODULE_PER_MILLE: u64 = 250;
pub const KERNEL_PER_MILLE: u64 = 40;
pub const KERNEL_CONSTANT_PER_MILLE: u64 = 500;
pub const KERNEL_SHIFT_EDGE_PER_MILLE: u64 = 500;
pub const KERNEL_SHARED_LIMBS_PER_MILLE: u64 = 300;
pub const KERNEL_SHIFT_EDGES: [u64; 14] = [0, 1, 63, 64, 65, 127, 128, 129, 191, 192, 255, 256, 257, u64::MAX];
pub const WIDE_SEED_SALT: u64 = 0x7769_6465_6e65_0001;
pub const TAIL_CALL_PER_MILLE: u64 = 500;
pub const SYSV_INT_ARG_REGISTERS: u32 = 6;
pub const SYSV_FLOAT_ARG_REGISTERS: u32 = 8;
pub const AAPCS64_INT_ARG_REGISTERS: u32 = 8;
pub const AAPCS64_FLOAT_ARG_REGISTERS: u32 = 8;
pub const STACK_ALIGN_BYTES: u32 = 16;
pub const INDEX_SPREAD_MIN: u64 = 4;
pub const PTR_ARITHMETIC_IN_I64_PER_MILLE: u64 = 300;
pub const SHARED_SWITCH_PER_MILLE: u64 = 300;
pub const SHARED_SWITCH_CASES_MIN: u64 = 3;
pub const SHARED_SWITCH_START_MAX: u64 = 8;
pub const OFFSET_INDEX_PER_MILLE: u64 = 330;
pub const ODD_STRIDE: u64 = 3;
pub const ODD_STRIDE_PER_MILLE: u64 = 150;
pub const STRUCTURED_SHUFFLE_PER_MILLE: u64 = 500;
pub const SWAP_CHUNKS: [u32; 3] = [2, 2, 4];
pub const PARAMS_MAX: u64 = 9;
pub const DATAS_MAX: u64 = 2;
pub const DATA_BYTES: u32 = 64;
pub const REGION_DEPTH_MAX: u32 = 3;
pub const INSTS_PER_REGION_MAX: u64 = 12;
pub const LOOP_ITERATIONS_MAX: u64 = 6;
pub const SLOTS_MAX: u64 = 3;
pub const SLOT_BYTES: u32 = 64;
pub const RECORD_BYTES: u32 = 32;
pub const NOALIAS_PER_MILLE: u64 = 300;
pub const NOALIAS_SEED_SALT: u64 = 0x6e6f_616c_6961_7300;
pub const INVOKE_SEED_SALT: u64 = 0x696e_766f_6b65_0001;
pub const INVOKE_PER_MILLE: u64 = 750;
pub const FILL_PER_MILLE: u64 = 300;
pub const ROTATE_PER_MILLE: u64 = 400;
pub const MERGE_PARAMS_MAX: u64 = 3;
pub const CALLS_PER_FUNCTION_MAX: u32 = 3;
pub const LOOP_MULTIPLIER_MAX: u64 = 64;
pub const FUNCTION_COST_MAX: u64 = 40_000;
pub const SWITCH_CASES_MAX: u64 = 12;
pub const SWITCH_SPAN: u64 = 16;
pub const SLOT_ALIGNS: [u32; 6] = [16, 16, 16, 32, 64, 128];
pub const DIVISORS: [u128; 16] = [
    1,
    2,
    3,
    5,
    7,
    8,
    10,
    16,
    25,
    60,
    100,
    125,
    641,
    1000,
    0x7fff_ffff,
    0xffff_ffff_0000_0001,
];

pub const SCALARS: [Type; 7] = [Type::I8, Type::I16, Type::I32, Type::I64, Type::I128, Type::F32, Type::F64];
pub const ABI_SCALARS: [Type; 6] = [Type::I8, Type::I16, Type::I32, Type::I64, Type::F32, Type::F64];
pub const FLAG_ADD_SEED_SALT: u64 = 0x666c_6167_6164_0001;
pub const FLAG_ADD_PER_MILLE: u64 = 300;
pub const FLAG_ADD_MATCH_PER_MILLE: u64 = 700;
pub const FLAG_ADD_REGISTER_PER_MILLE: u64 = 300;
pub const FLAG_ADD_NEGATIVE_PER_MILLE: u64 = 300;
pub const FLAG_ADD_CONSTANTS: [u128; 8] = [1, 3, 7, 4095, 4096, 0x5000, 0x7ff000, 0x12345];
pub const BIT_TEST_SEED_SALT: u64 = 0x6269_7474_6573_0001;
pub const BIT_TEST_PER_MILLE: u64 = 250;
pub const BIT_TEST_CONSTANT_PER_MILLE: u64 = 300;
pub const BIT_TEST_MASKED_PER_MILLE: u64 = 400;
pub const VECTOR_IDIOM_SEED_SALT: u64 = 0x7665_6369_6469_0001;
pub const VECTOR_SELECT_PER_MILLE: u64 = 150;
pub const VECTOR_SELECT_UNSIGNED_PER_MILLE: u64 = 500;
pub const VECTOR_SELECT_SIGN_BIAS_PER_MILLE: u64 = 850;
pub const VECTOR_REDUCE_PER_MILLE: u64 = 150;
pub const VECTOR_REDUCE_CONSTANT_PER_MILLE: u64 = 250;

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
    atomics: bool,
    vectors: bool,
    arm: bool,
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
    arm_prng: &'a mut Prng,
    arm_next: &'a mut usize,
    wide: &'a mut Prng,
    kernel_prng: &'a mut Prng,
    flag_prng: &'a mut Prng,
    bit_prng: &'a mut Prng,
    vector_prng: &'a mut Prng,
    kernels: bool,
    pool: Vec<Value>,
    slots: Vec<StackSlot>,
    callees: &'a [(FuncId, Signature, u64, SigId)],
    datas: Vec<(DataId, bool)>,
    noalias: Option<Value>,
    cell: DataId,
    rotate: bool,
    calls: u32,
    multiplier: u64,
    cost: u64,
    tiny: bool,
    shape: &'a mut Prng,
    shapes: bool,
    libc: Option<Libc>,
    helpers: Option<Helpers>,
    flat: bool,
    big_frame: bool,
}

pub fn generate(seed: u64) -> Generated {
    let mut prng = Prng::new(seed);
    let mut arm_prng = Prng::new(seed ^ ARM_SEED_SALT);
    let mut wide = Prng::new(seed ^ WIDE_SEED_SALT);
    let arm = arm_prng.chance(ARM_MODULE_PER_MILLE);
    let mut arm_next = arm_prng.index(ArmOp::ALL.len());
    let mut kernel_prng = Prng::new(seed ^ KERNEL_SEED_SALT);
    let mut flag_prng = Prng::new(seed ^ FLAG_ADD_SEED_SALT);
    let mut bit_prng = Prng::new(seed ^ BIT_TEST_SEED_SALT);
    let mut vector_prng = Prng::new(seed ^ VECTOR_IDIOM_SEED_SALT);
    let kernels = kernel_prng.chance(KERNEL_MODULE_PER_MILLE);
    let features = Features {
        wide: prng.chance(500),
        floats: prng.chance(700),
        rounding: prng.chance(500),
        frem: prng.chance(500),
        atomics: prng.chance(400),
        vectors: prng.chance(300),
        arm,
    };
    let scalars = features.scalars();
    let abi_scalars = features.abi_scalars();
    let mut module = Module::new();
    let mut shape = Prng::new(seed ^ SHAPE_SEED_SALT);
    let shapes = shape.chance(SHAPE_MODULE_PER_MILLE);
    let libc = (shapes && shape.chance(LIBC_PER_MILLE)).then(|| declare_libc(&mut module));
    let helpers = shapes.then(|| declare_helpers(&mut module, &mut shape));
    let count = prng.between(1, FUNCTIONS_MAX);
    let mut declared: Vec<(FuncId, Signature, u64, SigId)> = Vec::new();
    let mut datas = Vec::new();
    for index in 0..prng.between(0, DATAS_MAX) {
        let bytes: Vec<u8> = (0..DATA_BYTES).map(|_| prng.next_u64() as u8).collect();
        let tls = prng.chance(300);
        let id = module.declare_data(Data {
            name: format!("d{index}"),
            linkage: Linkage::Local,
            visibility: Visibility::Default,
            align: 16,
            mutable: true,
            tls,
            section: None,
            init: Some(DataInit::Bytes { bytes, relocs: Vec::new() }),
        });
        datas.push((id, tls));
    }
    let cell = module.declare_data(Data {
        name: "cell".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 8,
        mutable: true,
        tls: false,
        section: None,
        init: Some(DataInit::Bytes {
            bytes: vec![0; 8],
            relocs: Vec::new(),
        }),
    });
    datas.extend(helpers.map(|helpers| (helpers.zeros, false)));
    let mut side = Prng::new(seed ^ NOALIAS_SEED_SALT);
    let mut invoke_prng = Prng::new(seed ^ INVOKE_SEED_SALT);
    let mut exports = Vec::new();
    for index in 0..count {
        let export = index + 1 == count || prng.chance(400);
        let tiny = !export && prng.chance(300);
        let palette: &[Type] = if export { &abi_scalars } else { &scalars };
        let params: Vec<Type> = (0..prng.between(0, PARAMS_MAX)).map(|_| *prng.pick(palette)).collect();
        let returns: Vec<Type> = if export {
            vec![*prng.pick(palette)]
        } else {
            let mut returns: Vec<Type> = (0..prng.between(1, 2)).map(|_| *prng.pick(palette)).collect();
            if returns.len() > 1 && returns.contains(&Type::I128) {
                returns.truncate(1);
            }
            returns
        };
        let mut sig = Signature::new(&params, &returns);
        let noalias = !export && side.chance(NOALIAS_PER_MILLE);
        if noalias {
            sig.params.push(AbiParam {
                ty: Type::Ptr,
                kind: ParamKind::NoAlias { bytes: SLOT_BYTES },
            });
        }
        let linkage = if export { Linkage::Export } else { Linkage::Local };
        let id = module.declare_func(&format!("f{index}"), sig.clone(), linkage, Visibility::Default);
        let sig_id = module.add_sig(sig.clone());
        let mut builder = FunctionBuilder::new(&sig);
        let entry = builder.entry_block();
        let mut pool: Vec<Value> = builder.block_params(entry).to_vec();
        let noalias = if noalias { pool.pop() } else { None };
        let flat = shapes && !tiny && shape.chance(FLAT_PER_MILLE);
        let mut function = FunctionGen {
            features,
            scalars: scalars.clone(),
            prng: &mut prng,
            arm_prng: &mut arm_prng,
            arm_next: &mut arm_next,
            wide: &mut wide,
            kernel_prng: &mut kernel_prng,
            flag_prng: &mut flag_prng,
            bit_prng: &mut bit_prng,
            vector_prng: &mut vector_prng,
            kernels,
            pool,
            slots: Vec::new(),
            callees: &declared,
            datas: datas.clone(),
            noalias,
            cell,
            rotate: side.chance(ROTATE_PER_MILLE),
            calls: 0,
            multiplier: 1,
            cost: 0,
            tiny,
            shape: &mut shape,
            shapes,
            libc,
            helpers,
            flat,
            big_frame: false,
        };
        let slots = function.prng.between(0, SLOTS_MAX);
        let mut aligns = Vec::new();
        for _ in 0..slots {
            let align = *function.prng.pick(&SLOT_ALIGNS);
            let slot = builder.create_slot(SLOT_BYTES, align);
            function.slots.push(slot);
            aligns.push(align);
        }
        for slot in function.slots.clone() {
            let addr = builder.stack_addr(slot, 0);
            let zero = builder.iconst(Type::I8, 0);
            let length = builder.iconst(Type::I64, u128::from(SLOT_BYTES));
            builder.memset(addr, zero, length);
        }
        let filled = if side.chance(FILL_PER_MILLE) && !flat {
            let variants = shapes.then_some(&mut *function.shape);
            fill_loop(&mut builder, &mut side, &function.pool, variants)
        } else {
            Vec::new()
        };
        function.region(&mut builder, 0);
        let invoke_vals = if !declared.is_empty() && !tiny && invoke_prng.chance(INVOKE_PER_MILLE) && !flat {
            function.emit_invoke_patterns(&mut builder, &mut invoke_prng)
        } else {
            Vec::new()
        };
        let mut observed = function.pool.clone();
        observed.extend(invoke_vals);
        observed.extend(filled);
        for (slot, align) in function.slots.clone().into_iter().zip(aligns) {
            if align > 16 {
                let addr = builder.stack_addr(slot, 0);
                let bits = builder.cast(CastOp::Bitcast, Type::I64, addr);
                let mask = builder.iconst(Type::I64, u128::from(align - 1));
                observed.push(builder.binary(BinaryOp::Band, bits, mask));
            }
            for offset in (0..SLOT_BYTES).step_by(8) {
                let addr = builder.stack_addr(slot, 0);
                observed.push(builder.load(Type::I64, MemFlags::aligned(8), addr, i32::try_from(offset).expect("small")));
            }
        }
        let folded = function.fold(&mut builder, &observed);
        match tail_callee(&declared, &sig, function.cost, function.wide) {
            Some((callee, callee_sig, callee_cost, callee_sig_id)) => {
                function.cost += callee_cost;
                let mut args = Vec::with_capacity(callee_sig.params.len());
                let mut carried = false;
                for ty in callee_sig.param_types() {
                    if !carried && ty.is_int() {
                        args.push(function.narrow(&mut builder, folded, ty));
                        carried = true;
                    } else {
                        args.push(function.value(&mut builder, ty));
                    }
                }
                if function.wide.chance(300) {
                    let target = builder.func_addr(callee);
                    builder.tail_call_indirect(callee_sig_id, target, &args);
                } else {
                    builder.tail_call(callee, &args);
                }
            }
            None => {
                let first = function.narrow(&mut builder, folded, returns[0]);
                let mut values = vec![first];
                values.extend(returns[1..].iter().map(|ty| function.value(&mut builder, *ty)));
                builder.ret(&values);
            }
        }
        let cost = function.cost + 1;
        module.funcs[id].body = Some(builder.finish());
        declared.push((id, sig, cost, sig_id));
        if export {
            exports.push(id);
        }
    }
    nanorust_kernel_bodies::add_used(&mut module);
    exports.extend(helpers.map(|helpers| helpers.leaf));
    Generated { module, exports }
}

fn index_spread(range: u64) -> u64 {
    if range < 2 { 0 } else { 1 << (63 - (range - 1).leading_zeros()) }
}

fn arm_shift_operand(op: ArmOp) -> Option<(usize, u64, u64)> {
    match op {
        ArmOp::Shrn16 => Some((1, 1, 8)),
        ArmOp::Shrn32 => Some((1, 1, 16)),
        ArmOp::Shrn64 => Some((1, 1, 32)),
        ArmOp::Sli8 => Some((2, 0, 7)),
        ArmOp::Sli16 => Some((2, 0, 15)),
        ArmOp::Sli32 => Some((2, 0, 31)),
        ArmOp::Sli64 => Some((2, 0, 63)),
        ArmOp::Rshrn16 => Some((1, 1, 8)),
        ArmOp::Rshrn32 => Some((1, 1, 16)),
        ArmOp::Rshrn64 => Some((1, 1, 32)),
        ArmOp::FcvtzsFixed32
        | ArmOp::FcvtzuFixed32
        | ArmOp::ScvtfFixed32
        | ArmOp::UcvtfFixed32
        | ArmOp::FcvtzsFixedS32
        | ArmOp::FcvtzuFixedS32
        | ArmOp::ScvtfFixedS32
        | ArmOp::UcvtfFixedS32 => Some((1, 1, 32)),
        ArmOp::FcvtzsFixed64
        | ArmOp::FcvtzuFixed64
        | ArmOp::ScvtfFixed64
        | ArmOp::UcvtfFixed64
        | ArmOp::FcvtzsFixedD64
        | ArmOp::FcvtzuFixedD64
        | ArmOp::ScvtfFixedD64
        | ArmOp::UcvtfFixedD64 => Some((1, 1, 64)),
        _ => None,
    }
}

fn sysv_stack_bytes(types: &[Type]) -> u32 {
    let (mut ints, mut floats, mut stack) = (0u32, 0u32, 0u32);
    for ty in types {
        match ty {
            Type::F32 | Type::F64 => {
                if floats < SYSV_FLOAT_ARG_REGISTERS {
                    floats += 1;
                } else {
                    stack += 8;
                }
            }
            Type::I128 => {
                if ints + 2 <= SYSV_INT_ARG_REGISTERS {
                    ints += 2;
                } else {
                    stack = stack.next_multiple_of(16) + 16;
                }
            }
            _ => {
                if ints < SYSV_INT_ARG_REGISTERS {
                    ints += 1;
                } else {
                    stack += 8;
                }
            }
        }
    }
    stack.next_multiple_of(STACK_ALIGN_BYTES)
}

fn aapcs64_stack_bytes(types: &[Type], darwin: bool) -> u32 {
    let (mut ints, mut floats, mut stack) = (0u32, 0u32, 0u32);
    let slot = |stack: &mut u32, ty: Type| {
        let size = if darwin { ty.bytes() } else { 8 };
        *stack = stack.next_multiple_of(size) + size;
    };
    for ty in types {
        match ty {
            Type::F32 | Type::F64 => {
                if floats < AAPCS64_FLOAT_ARG_REGISTERS {
                    floats += 1;
                } else {
                    slot(&mut stack, *ty);
                }
            }
            Type::I128 => {
                let aligned = if darwin { ints } else { ints.next_multiple_of(2) };
                if aligned + 2 <= AAPCS64_INT_ARG_REGISTERS {
                    ints = aligned + 2;
                } else {
                    ints = AAPCS64_INT_ARG_REGISTERS;
                    stack = stack.next_multiple_of(16) + 16;
                }
            }
            _ => {
                if ints < AAPCS64_INT_ARG_REGISTERS {
                    ints += 1;
                } else {
                    slot(&mut stack, *ty);
                }
            }
        }
    }
    stack.next_multiple_of(STACK_ALIGN_BYTES)
}

fn stack_fits(callee: &Signature, caller: &Signature) -> bool {
    let (callee, caller) = (callee.param_types(), caller.param_types());
    sysv_stack_bytes(&callee) <= sysv_stack_bytes(&caller)
        && aapcs64_stack_bytes(&callee, false) <= aapcs64_stack_bytes(&caller, false)
        && aapcs64_stack_bytes(&callee, true) <= aapcs64_stack_bytes(&caller, true)
}

fn tail_callee(
    declared: &[(FuncId, Signature, u64, SigId)],
    sig: &Signature,
    cost: u64,
    wide: &mut Prng,
) -> Option<(FuncId, Signature, u64, SigId)> {
    if !wide.chance(TAIL_CALL_PER_MILLE) {
        return None;
    }
    let candidates: Vec<&(FuncId, Signature, u64, SigId)> = declared
        .iter()
        .filter(|(_, callee, callee_cost, _)| {
            callee.return_types() == sig.return_types()
                && !callee.params.iter().any(|param| matches!(param.kind, ParamKind::NoAlias { .. }))
                && callee.param_types().iter().any(|ty| ty.is_int())
                && stack_fits(callee, sig)
                && cost + callee_cost <= FUNCTION_COST_MAX
        })
        .collect();
    if candidates.is_empty() {
        return None;
    }
    Some(candidates[wide.index(candidates.len())].clone())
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
        self.slots.len() + self.datas.len() + usize::from(self.noalias.is_some())
    }

    fn region_addr(&mut self, builder: &mut FunctionBuilder, region: usize, offset: i32) -> Value {
        if let Some(base) = self.noalias
            && region == self.slots.len() + self.datas.len()
        {
            if offset == 0 {
                return base;
            }
            let delta = builder.iconst(Type::Ptr, u128::from(offset as u32));
            return builder.binary(BinaryOp::Iadd, base, delta);
        }
        if region < self.slots.len() {
            return builder.stack_addr(self.slots[region], offset);
        }
        let (data, tls) = self.datas[region - self.slots.len()];
        if !tls {
            return builder.data_addr(data, offset);
        }
        let base = builder.tls_addr(data);
        if offset == 0 {
            return base;
        }
        let delta = builder.iconst(Type::Ptr, u128::from(offset as u32));
        builder.binary(BinaryOp::Iadd, base, delta)
    }

    fn indexed(&mut self, builder: &mut FunctionBuilder, ty: Type) -> Option<Value> {
        let region = self.prng.index(self.region_count());
        let bytes = ty.bytes();
        let half = u64::from(SLOT_BYTES / bytes) / 2;
        let wide = self.prng.chance(500);
        let raw = self.value(builder, if wide { Type::I64 } else { Type::I32 });
        let odd = index_spread(half / ODD_STRIDE) >= INDEX_SPREAD_MIN && self.wide.chance(ODD_STRIDE_PER_MILLE);
        let stride = if odd { ODD_STRIDE } else { 1 };
        let range = half / stride;
        let spread = index_spread(range);
        let offset_index = spread >= INDEX_SPREAD_MIN && (odd || self.wide.chance(OFFSET_INDEX_PER_MILLE));
        let index_ty = if self.wide.chance(PTR_ARITHMETIC_IN_I64_PER_MILLE) {
            Type::I64
        } else {
            Type::Ptr
        };
        let index = match (wide, index_ty) {
            (true, Type::I64) => raw,
            (true, _) => builder.cast(CastOp::Bitcast, index_ty, raw),
            (false, _) => builder.cast(CastOp::Zext, index_ty, raw),
        };
        let limit = if offset_index { spread } else { range };
        let mask = builder.iconst(index_ty, u128::from(limit - 1));
        let mut index = builder.binary(BinaryOp::Band, index, mask);
        if offset_index {
            let k = builder.iconst(index_ty, u128::from(self.wide.between(1, range - spread)));
            index = builder.binary(BinaryOp::Iadd, index, k);
        }
        let scaled = if stride > 1 {
            let size = builder.iconst(index_ty, u128::from(u64::from(bytes) * stride));
            builder.binary(BinaryOp::Imul, index, size)
        } else if self.prng.chance(600) && bytes > 1 {
            let amount = builder.iconst(index_ty, u128::from(bytes.trailing_zeros()));
            builder.binary(BinaryOp::Ishl, index, amount)
        } else {
            let size = builder.iconst(index_ty, u128::from(bytes));
            builder.binary(BinaryOp::Imul, index, size)
        };
        let scaled = if index_ty == Type::Ptr {
            scaled
        } else {
            builder.cast(CastOp::Bitcast, Type::Ptr, scaled)
        };
        let base = self.region_addr(builder, region, 0);
        let mut addr = if self.prng.chance(500) {
            builder.binary(BinaryOp::Iadd, base, scaled)
        } else {
            builder.binary(BinaryOp::Iadd, scaled, base)
        };
        let displacement = self.prng.below(half) * u64::from(bytes);
        let mut offset = 0;
        if self.prng.chance(500) {
            let delta = builder.iconst(Type::Ptr, u128::from(displacement));
            addr = builder.binary(BinaryOp::Iadd, addr, delta);
        } else {
            offset = i32::try_from(displacement).expect("small");
        }
        let flags = MemFlags::aligned(bytes);
        let store = self.prng.chance(500);
        if store || self.prng.chance(300) {
            let value = self.value(builder, ty);
            let value = if ty.is_float() { self.canonical(builder, value) } else { value };
            builder.store(flags, value, addr, offset);
            if store {
                return None;
            }
        }
        let loaded = builder.load(ty, flags, addr, offset);
        Some(if ty.is_float() { self.canonical(builder, loaded) } else { loaded })
    }

    fn atomic(&mut self, builder: &mut FunctionBuilder) -> Option<Value> {
        let region = self.prng.index(self.region_count());
        let wide = self.features.wide && self.prng.chance(15);
        let ty = if wide || (self.features.wide && self.shapes && self.shape.chance(WIDE_ATOMIC_PER_MILLE)) {
            Type::I128
        } else {
            *self.prng.pick(&[Type::I8, Type::I16, Type::I32, Type::I64])
        };
        let bytes = ty.bytes();
        let offset = self.prng.below(u64::from(SLOT_BYTES / bytes)) as u32 * bytes;
        let addr = self.region_addr(builder, region, i32::try_from(offset).expect("small"));
        let loads = [AtomicOrdering::Relaxed, AtomicOrdering::Acquire, AtomicOrdering::SeqCst];
        let stores = [AtomicOrdering::Relaxed, AtomicOrdering::Release, AtomicOrdering::SeqCst];
        match self.prng.below(5) {
            0 => {
                let order = *self.prng.pick(&loads);
                Some(builder.atomic_load(ty, order, addr))
            }
            1 => {
                let order = *self.prng.pick(&stores);
                let value = self.value(builder, ty);
                builder.atomic_store(order, value, addr);
                None
            }
            2 => {
                let op = *self.prng.pick(RmwOp::ALL);
                let order = *self.prng.pick(&AtomicOrdering::ALL[..5]);
                let value = self.value(builder, ty);
                Some(builder.atomic_rmw(op, order, addr, value))
            }
            3 => {
                let expected = if self.prng.chance(500) {
                    builder.load(ty, MemFlags::aligned(bytes), addr, 0)
                } else {
                    self.value(builder, ty)
                };
                let replacement = self.value(builder, ty);
                let success = *self.prng.pick(&AtomicOrdering::ALL[..5]);
                let failure = *self.prng.pick(&loads);
                let (old, swapped) = builder.atomic_cas(success, failure, addr, expected, replacement);
                self.pool.push(swapped);
                Some(old)
            }
            _ => {
                let order = *self.prng.pick(&AtomicOrdering::ALL[1..]);
                builder.fence(order);
                None
            }
        }
    }

    fn vector_value(&mut self, builder: &mut FunctionBuilder) -> Value {
        let vectors = self.of_type(builder, Type::V128);
        if !vectors.is_empty() && self.prng.chance(600) {
            return vectors[self.prng.index(vectors.len())];
        }
        if self.prng.chance(150) {
            let imm = (u128::from(self.prng.next_u64()) << 64) | u128::from(self.prng.next_u64());
            return builder.iconst(Type::V128, imm);
        }
        let wide = self.value(builder, Type::I128);
        builder.cast(CastOp::Bitcast, Type::V128, wide)
    }

    fn canonical_lanes(&mut self, builder: &mut FunctionBuilder, lanes: Lanes, value: Value) -> Value {
        let ordered = builder.vector(VectorOp::CmpEq, lanes, value, value);
        let kept = builder.vector(VectorOp::And, lanes, value, ordered);
        let unordered = builder.vector(VectorOp::CmpUnord, lanes, value, value);
        let nan = if lanes.lane() == Type::F32 {
            builder.fconst(Type::F32, 0x7fc0_0000)
        } else {
            builder.fconst(Type::F64, 0x7ff8_0000_0000_0000)
        };
        let nan = builder.splat(lanes, nan);
        let patch = builder.vector(VectorOp::And, lanes, unordered, nan);
        builder.vector(VectorOp::Or, lanes, kept, patch)
    }

    fn lane_value(&mut self, builder: &mut FunctionBuilder, lanes: Lanes) -> Value {
        let value = self.value(builder, lanes.lane());
        if lanes.is_float() { self.canonical(builder, value) } else { value }
    }

    fn vector(&mut self, builder: &mut FunctionBuilder) -> Value {
        let a = self.vector_value(builder);
        if self.vector_prng.chance(VECTOR_SELECT_PER_MILLE) {
            return self.vector_select(builder, a);
        }
        if self.vector_prng.chance(VECTOR_REDUCE_PER_MILLE) {
            let lanes = *self.vector_prng.pick(&[Lanes::I8x16, Lanes::I16x8, Lanes::I32x4, Lanes::I64x2]);
            let op = *self.vector_prng.pick(VectorReduceOp::ALL);
            let arg = if self.vector_prng.chance(VECTOR_REDUCE_CONSTANT_PER_MILLE) {
                let imm = (u128::from(self.vector_prng.next_u64()) << 64) | u128::from(self.vector_prng.next_u64());
                builder.iconst(Type::V128, imm)
            } else {
                a
            };
            return builder.vector_reduce(op, lanes, arg);
        }
        let lanes = *self.prng.pick(Lanes::ALL);
        match self.prng.weighted(&[8, 3, 2, 3, 2, 2, 2, 1]) {
            0 => {
                let arithmetic = |op: VectorOp| matches!(op, VectorOp::Add | VectorOp::Sub | VectorOp::Mul | VectorOp::Div);
                let legal: Vec<VectorOp> = VectorOp::ALL
                    .iter()
                    .copied()
                    .filter(|op| op.legal(lanes))
                    .filter(|op| !(*op == VectorOp::PackU && lanes == Lanes::I32x4))
                    .filter(|op| {
                        !lanes.is_float()
                            || (self.shapes && arithmetic(*op))
                            || matches!(
                                op,
                                VectorOp::And
                                    | VectorOp::Or
                                    | VectorOp::Xor
                                    | VectorOp::AndNot
                                    | VectorOp::CmpEq
                                    | VectorOp::CmpLt
                                    | VectorOp::CmpLe
                                    | VectorOp::CmpUnord
                                    | VectorOp::UnpackLo
                                    | VectorOp::UnpackHi
                            )
                    })
                    .collect();
                let op = legal[self.prng.index(legal.len())];
                let b = self.vector_value(builder);
                let made = builder.vector(op, lanes, a, b);
                if lanes.is_float() && arithmetic(op) {
                    self.canonical_lanes(builder, lanes, made)
                } else {
                    made
                }
            }
            1 => {
                let legal: Vec<VectorShiftOp> = VectorShiftOp::ALL.iter().copied().filter(|op| op.legal(lanes)).collect();
                if legal.is_empty() {
                    return builder.vector(VectorOp::Xor, Lanes::I8x16, a, a);
                }
                let op = legal[self.prng.index(legal.len())];
                let amount = if self.prng.chance(700) {
                    let bits = self.prng.below(u64::from(lanes.lane_bits()) + 2);
                    builder.iconst(Type::I32, u128::from(bits))
                } else {
                    self.value(builder, Type::I32)
                };
                builder.vector_shift(op, lanes, a, amount)
            }
            2 => {
                let scalar = self.lane_value(builder, lanes);
                builder.splat(lanes, scalar)
            }
            3 => {
                let lane = self.prng.below(u64::from(lanes.count())) as u8;
                let scalar = builder.extract_lane(lanes, a, lane);
                if lanes.is_float() {
                    self.canonical(builder, scalar)
                } else {
                    scalar
                }
            }
            4 => {
                let lane = self.prng.below(u64::from(lanes.count())) as u8;
                let scalar = self.lane_value(builder, lanes);
                builder.insert_lane(lanes, a, scalar, lane)
            }
            5 => {
                let b = self.vector_value(builder);
                let mut mask = [0u8; 16];
                for byte in &mut mask {
                    *byte = self.prng.below(32) as u8;
                }
                if self.wide.chance(STRUCTURED_SHUFFLE_PER_MILLE) {
                    mask = self.structured_mask();
                }
                builder.shuffle(a, b, mask)
            }
            6 => {
                let lanes = if lanes == Lanes::I16x8 { Lanes::I8x16 } else { lanes };
                builder.movemask(lanes, a)
            }

            _ => {
                let op = *self.prng.pick(&[X86Op::Pmaddwd, X86Op::Psadbw]);
                let b = self.vector_value(builder);
                builder.x86(op, &[a, b], 0)
            }
        }
    }

    fn structured_mask(&mut self) -> [u8; 16] {
        let source = if self.wide.chance(500) { 0u8 } else { 16u8 };
        let mut mask = [0u8; 16];
        match self.wide.below(6) {
            0 => {
                for word in 0..8 {
                    let pick = self.wide.below(16) as u8;
                    mask[2 * word] = 2 * pick;
                    mask[2 * word + 1] = 2 * pick + 1;
                }
            }
            1 | 2 => {
                let low_half = self.wide.chance(500);
                for word in 0..8u8 {
                    let fixed = if low_half { word >= 4 } else { word < 4 };
                    let pick = if fixed {
                        word
                    } else if low_half {
                        self.wide.below(4) as u8
                    } else {
                        4 + self.wide.below(4) as u8
                    };
                    let byte = source + 2 * pick;
                    mask[2 * usize::from(word)] = byte;
                    mask[2 * usize::from(word) + 1] = byte + 1;
                }
            }
            3 => {
                for dword in 0..4 {
                    let pick = self.wide.below(8) as u8;
                    for byte in 0..4 {
                        mask[4 * dword + byte] = 4 * pick + byte as u8;
                    }
                }
            }
            4 => {
                let width = 1u8 << self.wide.below(4);
                let high = if self.wide.chance(500) { 8u8 } else { 0 };
                let (first, second) = if self.wide.chance(500) { (0u8, 16u8) } else { (16, 0) };
                let mut at = 0usize;
                for element in 0..8 / width {
                    for side in [first, second] {
                        for byte in 0..width {
                            mask[at] = side + high + element * width + byte;
                            at += 1;
                        }
                    }
                }
            }
            _ => {
                let start = 1 + self.wide.below(15) as u8;
                let single = self.wide.chance(500);
                for (index, byte) in mask.iter_mut().enumerate() {
                    let at = start + index as u8;
                    *byte = if single { source + at % 16 } else { at };
                }
            }
        }
        mask
    }

    fn arm(&mut self, builder: &mut FunctionBuilder) -> Value {
        let op = ArmOp::ALL[*self.arm_next % ArmOp::ALL.len()];
        *self.arm_next += 1;
        let types = op.operand_types();
        let mut operands = Vec::with_capacity(op.arity());
        let shift = arm_shift_operand(op);
        for (position, ty) in types[..op.arity()].iter().enumerate() {
            let operand = if let Some((_, low, high)) = shift.filter(|(at, _, _)| *at == position) {
                builder.iconst(*ty, u128::from(self.arm_prng.between(low, high)) & ty.mask())
            } else if *ty == Type::V128 {
                self.vector_value(builder)
            } else if ty.is_int() && self.arm_prng.chance(ARM_CONSTANT_OPERAND_PER_MILLE) {
                let amount = self.arm_prng.below(ARM_CONSTANT_OPERAND_MAX);
                if *ty == Type::I64 && self.arm_prng.chance(300) {
                    let narrow = builder.iconst(Type::I32, u128::from(amount));
                    builder.cast(CastOp::Zext, Type::I64, narrow)
                } else {
                    builder.iconst(*ty, u128::from(amount) & ty.mask())
                }
            } else {
                self.value(builder, *ty)
            };
            operands.push(operand);
        }
        let result = builder.arm(op, &operands);
        match op.result_type() {
            Type::V128 => result,
            Type::I64 => builder.splat(Lanes::I64x2, result),
            Type::I16 => builder.splat(Lanes::I16x8, result),
            Type::I8 => builder.splat(Lanes::I8x16, result),
            Type::F32 => builder.splat(Lanes::F32x4, result),
            Type::F64 => builder.splat(Lanes::F64x2, result),
            _ => builder.splat(Lanes::I32x4, result),
        }
    }

    fn inst(&mut self, builder: &mut FunctionBuilder) {
        self.cost += self.multiplier;
        if self.kernels && self.kernel_prng.chance(KERNEL_PER_MILLE) {
            self.kernel(builder);
            return;
        }
        let ty = self.scalar();
        let memory = if self.region_count() == 0 { 0 } else { 3 };
        let atomics = if self.features.atomics { memory } else { 0 };
        let vectors = if self.features.vectors { 3 } else { 0 };
        let calls = if self.callees.is_empty() || self.calls >= CALLS_PER_FUNCTION_MAX {
            0
        } else {
            2
        };
        let escapes = if self.noalias.is_some() { 40 } else { 0 };
        let arm = if self.features.arm { 4 } else { 0 };
        let swaps = if self.slots.is_empty() { 0 } else { 2 };
        let made = match self.prng.weighted(&[
            12, 5, 3, 4, 3, 6, memory, memory, calls, 2, calls, memory, memory, memory, atomics, vectors, 2, escapes, arm, swaps,
        ]) {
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
                let mut fresh: Option<Value> = None;
                let mut args: Vec<Value> = Vec::with_capacity(sig.params.len());
                for param in &sig.params {
                    if matches!(param.kind, ParamKind::NoAlias { .. }) {
                        let slot = builder.create_slot(SLOT_BYTES, 8);
                        let addr = builder.stack_addr(slot, 0);
                        let zero = builder.iconst(Type::I8, 0);
                        let length = builder.iconst(Type::I64, u128::from(SLOT_BYTES));
                        builder.memset(addr, zero, length);
                        fresh = Some(addr);
                        args.push(addr);
                    } else {
                        args.push(self.value(builder, param.ty));
                    }
                }
                let results = if self.prng.chance(300) {
                    let target = builder.func_addr(callee);
                    builder.call_indirect(sig_id, target, &args, &sig.return_types())
                } else {
                    builder.call(callee, &args, &sig.return_types())
                };
                self.calls += 1;
                self.pool.extend(results);
                if let Some(addr) = fresh {
                    let offset = self.prng.below(u64::from(SLOT_BYTES / 8)) * 8;
                    let seen = builder.load(Type::I64, MemFlags::aligned(8), addr, i32::try_from(offset).expect("small"));
                    self.pool.push(seen);
                }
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
                let variable = self.shapes && self.shape.chance(VARIABLE_LENGTH_PER_MILLE);
                let start = if variable {
                    start.min(u64::from(SLOT_BYTES) - VARIABLE_LENGTH_BYTES_MAX)
                } else {
                    start
                };
                let dst = self.region_addr(builder, destination, i32::try_from(start).expect("small"));
                let len = if variable {
                    self.masked(builder, Type::I64, VARIABLE_LENGTH_BYTES_MAX)
                } else {
                    builder.iconst(Type::I64, u128::from(length))
                };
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
            13 => match self.indexed(builder, ty) {
                Some(value) => value,
                None => return,
            },
            14 => match self.atomic(builder) {
                Some(value) => value,
                None => return,
            },
            15 => self.vector(builder),
            16 => match self.record(builder, ty) {
                Some(value) => value,
                None => return,
            },
            17 => match self.escape(builder, ty) {
                Some(value) => value,
                None => return,
            },
            18 => self.arm(builder),
            19 => {
                self.swap(builder);
                return;
            }
            _ => self.constant(builder, ty),
        };
        self.pool.push(made);
    }

    fn kernel(&mut self, builder: &mut FunctionBuilder) {
        let kernel = *self.kernel_prng.pick(Kernel::ALL);
        let info = kernel.info();
        let mut operands = Vec::with_capacity(info.operands.len());
        for ty in info.operands {
            let candidates = self.of_type(builder, *ty);
            let operand = if candidates.is_empty() || self.kernel_prng.chance(KERNEL_CONSTANT_PER_MILLE) {
                let bits = scalar_bits(self.kernel_prng, *ty);
                builder.iconst(*ty, bits)
            } else {
                candidates[self.kernel_prng.index(candidates.len())]
            };
            operands.push(operand);
        }
        if kernel.is_shift() && self.kernel_prng.chance(KERNEL_SHIFT_EDGE_PER_MILLE) {
            let amount = KERNEL_SHIFT_EDGES[self.kernel_prng.index(KERNEL_SHIFT_EDGES.len())];
            let last = operands.len() - 1;
            operands[last] = builder.iconst(Type::I64, u128::from(amount));
        }
        let half = operands.len() / 2;
        if operands.len() % 2 == 0 && half > 1 && self.kernel_prng.chance(KERNEL_SHARED_LIMBS_PER_MILLE) {
            let kept = self.kernel_prng.index(half + 1);
            for index in 0..half {
                if index != kept {
                    operands[half + index] = operands[index];
                }
            }
        }
        let results = builder.kernel(kernel, &operands);
        self.pool.extend(results);
    }

    fn swap(&mut self, builder: &mut FunctionBuilder) {
        let vector = self.features.vectors && self.wide.chance(400);
        let (ty, chunk, chunks) = if vector {
            (Type::V128, 16u32, 2u32)
        } else {
            (Type::I64, 8u32, *self.wide.pick(&SWAP_CHUNKS))
        };
        let span = chunk * chunks;
        let first = self.wide.index(self.slots.len());
        let (a, offset_a, b, offset_b) = if self.slots.len() == 1 || self.wide.chance(250) {
            let base = builder.stack_addr(self.slots[first], 0);
            (base, 0, base, span)
        } else {
            let second = (first + 1 + self.wide.index(self.slots.len() - 1)) % self.slots.len();
            let slots_fit = u64::from((SLOT_BYTES - span) / chunk) + 1;
            let offset_a = self.wide.below(slots_fit) as u32 * chunk;
            let offset_b = self.wide.below(slots_fit) as u32 * chunk;
            let a = builder.stack_addr(self.slots[first], 0);
            let b = builder.stack_addr(self.slots[second], 0);
            (a, offset_a, b, offset_b)
        };
        let flags = MemFlags::aligned(chunk);
        for index in 0..chunks {
            let at_a = i32::try_from(offset_a + index * chunk).expect("small");
            let at_b = i32::try_from(offset_b + index * chunk).expect("small");
            let from_a = builder.load(ty, flags, a, at_a);
            let from_b = builder.load(ty, flags, b, at_b);
            builder.store(flags, from_b, a, at_a);
            builder.store(flags, from_a, b, at_b);
        }
    }

    fn escape(&mut self, builder: &mut FunctionBuilder, ty: Type) -> Option<Value> {
        let base = self.noalias?;
        if !ty.is_int() || ty.bytes() > 8 {
            return None;
        }
        let bytes = ty.bytes();
        let offset = i32::try_from(self.prng.below(u64::from(SLOT_BYTES / bytes)) * u64::from(bytes)).expect("small");
        let before = builder.load(ty, MemFlags::aligned(bytes), base, offset);
        let cell = builder.data_addr(self.cell, 0);
        let volatile = MemFlags {
            align_log2: 3,
            volatile: true,
        };
        builder.store(volatile, base, cell, 0);
        let copy = builder.load(Type::Ptr, MemFlags::aligned(8), cell, 0);
        let value = self.value(builder, ty);
        builder.store(MemFlags::aligned(bytes), value, copy, offset);
        self.pool.push(before);
        Some(builder.load(ty, MemFlags::aligned(bytes), base, offset))
    }

    fn record(&mut self, builder: &mut FunctionBuilder, ty: Type) -> Option<Value> {
        let fields: [(Type, i32); 7] = [
            (Type::I8, 0),
            (Type::I8, 1),
            (Type::I16, 2),
            (Type::I32, 4),
            (Type::I64, 8),
            (Type::I64, 16),
            (Type::I64, 24),
        ];
        let first = builder.create_slot(RECORD_BYTES, 8);
        let second = builder.create_slot(RECORD_BYTES, 8);
        let source = builder.stack_addr(first, 0);
        for (field_ty, offset) in fields {
            let value = self.value(builder, field_ty);
            builder.store(MemFlags::aligned(field_ty.bytes()), value, source, offset);
        }
        let len = builder.iconst(Type::I64, u128::from(RECORD_BYTES));
        let copy = builder.stack_addr(second, 0);
        builder.memcpy(copy, source, len);
        if self.region_count() > 0 && self.prng.chance(500) {
            let region = self.prng.index(self.region_count());
            let dst = self.region_addr(builder, region, 0);
            builder.memcpy(dst, copy, len);
        }
        let (field_ty, offset) = *fields.iter().find(|(field_ty, _)| *field_ty == ty)?;
        Some(builder.load(field_ty, MemFlags::aligned(field_ty.bytes()), copy, offset))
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
        let mut a = a;
        let b = match op {
            BinaryOp::Udiv | BinaryOp::Sdiv | BinaryOp::Urem | BinaryOp::Srem if self.prng.chance(500) => {
                let signed = matches!(op, BinaryOp::Sdiv | BinaryOp::Srem);
                let divisor = self.divisor(ty, signed);
                let constant = builder.iconst(ty, divisor);
                if self.prng.chance(400) {
                    let small = self.value(builder, ty);
                    let mask = builder.iconst(ty, 0xff);
                    let small = builder.binary(BinaryOp::Band, small, mask);
                    let multiple = builder.binary(BinaryOp::Imul, small, constant);
                    let nudge = builder.iconst(ty, u128::from(self.prng.below(3)));
                    a = builder.binary(BinaryOp::Isub, multiple, nudge);
                }
                constant
            }
            BinaryOp::Udiv | BinaryOp::Sdiv | BinaryOp::Urem | BinaryOp::Srem => self.nonzero(builder, ty),
            _ => self.value(builder, ty),
        };
        builder.binary(op, a, b)
    }

    fn divisor(&mut self, ty: Type, signed: bool) -> u128 {
        let mask = ty.mask();
        let top = 1u128 << (ty.bits() - 1);
        let magnitude = match self.prng.weighted(&[6, 2, 2, 1]) {
            0 => *self.prng.pick(&DIVISORS),
            1 => 1u128 << self.prng.below(u64::from(ty.bits())),
            2 => top - 1 - self.prng.below(3) as u128,
            _ => u128::from(self.prng.next_u64()) | 1,
        };
        let negate = signed && self.prng.chance(400);
        let divisor = if negate { magnitude.wrapping_neg() } else { magnitude } & mask;
        if divisor == 0 || (signed && divisor == mask) {
            return 3;
        }
        divisor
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
        let count = if self.flat && depth == 0 {
            if self.shape.chance(FLAT_HUGE_PER_MILLE) {
                FLAT_HUGE_INSTS
            } else {
                FLAT_INSTS
            }
        } else {
            count
        };
        for _ in 0..count {
            if self.shapes && !self.tiny && self.shape.chance(SHAPE_PER_MILLE) {
                self.shape(builder, depth);
            }
            let nested = if depth < REGION_DEPTH_MAX && !self.tiny { 1 } else { 0 };
            let nested = if self.flat && depth > 0 { 0 } else { nested };
            let loops = if self.flat { 0 } else { 2 * nested };
            match self.prng.weighted(&[20, 2 * nested, loops, nested]) {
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
        let mut cond = self.condition(builder);
        if self.flag_prng.chance(FLAG_ADD_PER_MILLE)
            && let Some((tested, sum)) = self.flag_add(builder)
        {
            cond = tested;
            self.pool.push(sum);
        } else if self.bit_prng.chance(BIT_TEST_PER_MILLE)
            && let Some(tested) = self.bit_test(builder)
        {
            cond = tested;
        }
        let saved = self.pool.len();
        let then_block = builder.create_block();
        let else_block = builder.create_block();
        let merge = self.open_merge(builder, &types);
        builder.brif(cond, then_block, &[], else_block, &[]);
        self.enter(builder, then_block, depth, merge, &types);
        self.enter(builder, else_block, depth, merge, &types);
        self.land(builder, merge, saved);
    }

    fn flag_add(&mut self, builder: &mut FunctionBuilder) -> Option<(Value, Value)> {
        let ty = *self.flag_prng.pick(&[Type::I32, Type::I64]);
        let candidates = self.of_type(builder, ty);
        if candidates.is_empty() {
            return None;
        }
        let a = candidates[self.flag_prng.index(candidates.len())];
        let cond = *self.flag_prng.pick(IntCC::ALL);
        let matched = self.flag_prng.chance(FLAG_ADD_MATCH_PER_MILLE);
        if self.flag_prng.chance(FLAG_ADD_REGISTER_PER_MILLE) {
            let b = candidates[self.flag_prng.index(candidates.len())];
            let sum = if matched {
                builder.binary(BinaryOp::Isub, a, b)
            } else {
                builder.binary(BinaryOp::Isub, b, a)
            };
            return Some((builder.icmp(cond, a, b), sum));
        }
        let signed_constant = |prng: &mut Prng| {
            let value = *prng.pick(&FLAG_ADD_CONSTANTS) & ty.mask();
            if prng.chance(FLAG_ADD_NEGATIVE_PER_MILLE) {
                value.wrapping_neg() & ty.mask()
            } else {
                value
            }
        };
        let c = signed_constant(self.flag_prng);
        let compared = builder.iconst(ty, c);
        let tested = builder.icmp(cond, a, compared);
        let sum = match (matched, self.flag_prng.chance(500)) {
            (true, true) => {
                let addend = builder.iconst(ty, c.wrapping_neg() & ty.mask());
                builder.binary(BinaryOp::Iadd, a, addend)
            }
            (true, false) => builder.binary(BinaryOp::Isub, a, compared),
            (false, _) => {
                let addend = builder.iconst(ty, signed_constant(self.flag_prng));
                builder.binary(BinaryOp::Iadd, a, addend)
            }
        };
        Some((tested, sum))
    }

    fn vector_select(&mut self, builder: &mut FunctionBuilder, a: Value) -> Value {
        let lanes = *self.vector_prng.pick(&[Lanes::I8x16, Lanes::I16x8, Lanes::I32x4, Lanes::I64x2]);
        let b = self.vector_value(builder);
        let (mut u, mut v) = if self.vector_prng.chance(500) { (a, b) } else { (b, a) };
        if self.vector_prng.chance(VECTOR_SELECT_UNSIGNED_PER_MILLE) {
            let bits = lanes.lane_bits();
            let bit = if self.vector_prng.chance(VECTOR_SELECT_SIGN_BIAS_PER_MILLE) {
                bits - 1
            } else {
                self.vector_prng.below(u64::from(bits)) as u32
            };
            let lane = builder.iconst(lanes.lane(), 1u128 << bit);
            let bias = builder.splat(lanes, lane);
            u = builder.vector(VectorOp::Xor, Lanes::I64x2, u, bias);
            v = builder.vector(VectorOp::Xor, Lanes::I64x2, bias, v);
        }
        let mut mask = builder.vector(VectorOp::CmpGtS, lanes, u, v);
        if self.vector_prng.chance(500) {
            let ones = builder.iconst(Type::V128, u128::MAX);
            mask = builder.vector(VectorOp::Xor, Lanes::I64x2, mask, ones);
        }
        let (x, y) = if self.vector_prng.chance(500) { (a, b) } else { (b, a) };
        let take = if self.vector_prng.chance(500) {
            builder.vector(VectorOp::And, Lanes::I64x2, mask, x)
        } else {
            builder.vector(VectorOp::And, Lanes::I8x16, x, mask)
        };
        let keep = builder.vector(VectorOp::AndNot, Lanes::I64x2, mask, y);
        if self.vector_prng.chance(500) {
            builder.vector(VectorOp::Or, Lanes::I64x2, take, keep)
        } else {
            builder.vector(VectorOp::Or, Lanes::I32x4, keep, take)
        }
    }

    fn bit_test(&mut self, builder: &mut FunctionBuilder) -> Option<Value> {
        let ty = *self.bit_prng.pick(&[Type::I8, Type::I16, Type::I32, Type::I64]);
        let candidates = self.of_type(builder, ty);
        if candidates.is_empty() {
            return None;
        }
        let x = candidates[self.bit_prng.index(candidates.len())];
        if self.bit_prng.chance(BIT_TEST_CONSTANT_PER_MILLE) {
            let bit = self.bit_prng.below(u64::from(ty.bits()));
            let mask = builder.iconst(ty, 1u128 << bit);
            return Some(builder.binary(BinaryOp::Band, x, mask));
        }
        let amount_ty = *self.bit_prng.pick(&[Type::I8, Type::I32, Type::I64]);
        let amounts = self.of_type(builder, amount_ty);
        if amounts.is_empty() {
            return None;
        }
        let mut amount = amounts[self.bit_prng.index(amounts.len())];
        if self.bit_prng.chance(BIT_TEST_MASKED_PER_MILLE) {
            let width = u128::from(ty.bits()) * u128::from(*self.bit_prng.pick(&[1u32, 1, 2]));
            let mask = builder.iconst(amount_ty, width - 1);
            amount = builder.binary(BinaryOp::Band, amount, mask);
        }
        let one = builder.iconst(ty, 1);
        let bit = builder.binary(BinaryOp::Ishl, one, amount);
        Some(builder.binary(BinaryOp::Band, x, bit))
    }

    fn switch(&mut self, builder: &mut FunctionBuilder, depth: u32) {
        let mut types = self.merge_types();
        types.push(Type::I64);
        let ty = self.int_type();
        let scrutinee = self.value(builder, ty);
        let mask = builder.iconst(ty, u128::from(SWITCH_SPAN - 1));
        let mut arg = builder.binary(BinaryOp::Band, scrutinee, mask);
        let shared = self.wide.chance(SHARED_SWITCH_PER_MILLE);
        let stride = u128::from(*self.prng.pick(&[1u64, 1, 1, 2, 3, 16]));
        let stride = if shared && stride > 3 { 1 } else { stride };
        if stride != 1 {
            let factor = builder.iconst(ty, stride);
            arg = builder.binary(BinaryOp::Imul, arg, factor);
        }
        let start = match self.prng.below(4) {
            0 => 0,
            1 => ty.mask() - self.prng.below(SWITCH_SPAN) as u128,
            2 => (1u128 << (ty.bits() - 1)) - self.prng.below(SWITCH_SPAN) as u128,
            _ => scalar_bits(self.prng, ty),
        } & ty.mask();
        let start = if shared {
            u128::from(self.wide.below(SHARED_SWITCH_START_MAX))
        } else {
            start
        };
        if start != 0 {
            let offset = builder.iconst(ty, start);
            arg = builder.binary(BinaryOp::Iadd, arg, offset);
        }
        let saved = self.pool.len();
        let count = self.prng.between(1, SWITCH_CASES_MAX);
        let count = if shared { count.max(SHARED_SWITCH_CASES_MIN) } else { count };
        let mut steps: Vec<u64> = (0..SWITCH_SPAN).collect();
        for index in 0..steps.len() {
            let other = index + self.prng.index(steps.len() - index);
            steps.swap(index, other);
        }
        steps.truncate(count as usize);
        let target = shared.then(|| builder.create_block());
        let cases: Vec<(u128, Block)> = steps
            .iter()
            .map(|step| {
                let block = target.unwrap_or_else(|| builder.create_block());
                ((start + u128::from(*step) * stride) & ty.mask(), block)
            })
            .collect();
        let default = builder.create_block();
        let merge = self.open_merge(builder, &types);
        builder.switch(arg, &cases, default);
        let distinct = if shared { 1 } else { cases.len() };
        for (_, block) in &cases[..distinct] {
            self.enter(builder, *block, depth, merge, &types);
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
        let rotated = self.rotate && bound.is_none() && iterations > 0;
        let exit = self.open_merge(builder, &types);
        let zero = builder.iconst(Type::I32, 0);
        let mut initial = vec![zero];
        initial.extend(self.values_for(builder, &types[..types.len() - 1]));
        let start = builder.iconst(Type::I64, 0);
        initial.push(start);
        builder.jump(header, &initial);
        builder.switch_to_block(header);
        if !rotated {
            let body = builder.create_block();
            let limit = match bound {
                Some(bound) => bound,
                None => builder.iconst(Type::I32, u128::from(iterations)),
            };
            let more = builder.icmp(IntCC::Ult, counter, limit);
            builder.brif(more, body, &[], exit, &carried);
            builder.switch_to_block(body);
            builder.seal_block(body);
        }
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
        if rotated {
            let limit = builder.iconst(Type::I32, u128::from(iterations));
            let more = builder.icmp(IntCC::Ult, next, limit);
            builder.brif(more, header, &back, exit, &back[1..]);
        } else {
            builder.jump(header, &back);
        }
        builder.seal_block(header);
        self.land(builder, exit, saved);
    }

    fn pick_invoke_callee(&self, prng: &mut Prng) -> Option<(FuncId, Signature, u64, SigId)> {
        let mut choices = Vec::new();
        for (id, sig, cost, sig_id) in self.callees {
            if self.cost + *cost * 4 <= FUNCTION_COST_MAX {
                choices.push((*id, sig.clone(), *cost, *sig_id));
            }
        }
        if choices.is_empty() {
            return None;
        }
        Some(choices.swap_remove(prng.index(choices.len())))
    }

    fn make_cleanup(&mut self, builder: &mut FunctionBuilder, tag: u64) -> Block {
        let cleanup = builder.create_block();
        builder.set_catch(cleanup);
        let _exc = builder.append_block_param(cleanup, Type::Ptr);
        let saved_block = builder.current_block();
        builder.switch_to_block(cleanup);
        let addr = builder.data_addr(self.cell, 0);
        let marker = builder.iconst(Type::I64, u128::from(tag));
        builder.store(MemFlags::aligned(8), marker, addr, 0);
        builder.trap();
        if let Some(prev) = saved_block {
            builder.switch_to_block(prev);
        }
        cleanup
    }

    fn emit_single_invoke(
        &mut self,
        builder: &mut FunctionBuilder,
        prng: &mut Prng,
        callee_info: &(FuncId, Signature, u64, SigId),
        cleanup: Block,
        pass_result_as_param: bool,
    ) -> (Block, Value) {
        let (callee_id, sig, cost, sig_id) = callee_info;
        let indirect = prng.chance(700);
        let mut args = Vec::with_capacity(sig.params.len() + usize::from(indirect));
        let callee = if indirect {
            let fn_slot = builder.create_slot(8, 8);
            let fn_addr = builder.stack_addr(fn_slot, 0);
            let fptr = builder.func_addr(*callee_id);
            builder.atomic_store(AtomicOrdering::Relaxed, fptr, fn_addr);
            let opaque_fptr = builder.atomic_load(Type::Ptr, AtomicOrdering::Relaxed, fn_addr);
            args.push(opaque_fptr);
            Callee::Indirect(*sig_id)
        } else {
            Callee::Direct(*callee_id)
        };
        for param in &sig.params {
            if matches!(param.kind, ParamKind::NoAlias { .. }) {
                let slot = builder.create_slot(SLOT_BYTES, 8);
                let addr = builder.stack_addr(slot, 0);
                let zero = builder.iconst(Type::I8, 0);
                let len = builder.iconst(Type::I64, u128::from(SLOT_BYTES));
                builder.memset(addr, zero, len);
                args.push(addr);
            } else {
                args.push(self.value(builder, param.ty));
            }
        }
        let normal = builder.create_block();
        let ret_ty = sig.returns[0].ty;
        let ret_types: Vec<Type> = sig.returns.iter().map(|p| p.ty).collect();
        let results = builder.invoke(callee, &args, &ret_types, (normal, &[]), (cleanup, &[]));
        if pass_result_as_param {
            let raw0 = results[0];
            let next_block = builder.create_block();
            let next_param = builder.append_block_param(next_block, ret_ty);
            builder.switch_to_block(normal);
            builder.seal_block(normal);
            builder.jump(next_block, &[raw0]);
            builder.switch_to_block(next_block);
            builder.seal_block(next_block);
            self.cost += *cost;
            let value = if ret_ty.is_float() {
                self.canonical(builder, next_param)
            } else {
                next_param
            };
            return (next_block, value);
        }
        self.cost += *cost;
        builder.switch_to_block(normal);
        builder.seal_block(normal);
        let value = results[0];
        let value = if ret_ty.is_float() { self.canonical(builder, value) } else { value };
        (normal, value)
    }

    fn emit_invoke_patterns(&mut self, builder: &mut FunctionBuilder, prng: &mut Prng) -> Vec<Value> {
        let Some(callee_info) = self.pick_invoke_callee(prng) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        let mut cleanups = Vec::new();
        let shared_cleanup = self.make_cleanup(builder, 0x1001);
        cleanups.push(shared_cleanup);

        let cond = self.condition(builder);
        let left = builder.create_block();
        let right = builder.create_block();
        let merge = builder.create_block();
        let merge_param = builder.append_block_param(merge, Type::I64);
        builder.brif(cond, left, &[], right, &[]);

        let saved_diamond = self.pool.len();
        builder.switch_to_block(left);
        builder.seal_block(left);
        let (_, left_val) = self.emit_single_invoke(builder, prng, &callee_info, shared_cleanup, false);
        let left_wide = self.widen(builder, left_val);
        builder.jump(merge, &[left_wide]);
        self.pool.truncate(saved_diamond);

        builder.switch_to_block(right);
        builder.seal_block(right);
        if prng.chance(600) {
            let right_cleanup = if prng.chance(500) {
                shared_cleanup
            } else {
                let c = self.make_cleanup(builder, 0x1002);
                cleanups.push(c);
                c
            };
            let (_, right_val) = self.emit_single_invoke(builder, prng, &callee_info, right_cleanup, false);
            let right_wide = self.widen(builder, right_val);
            builder.jump(merge, &[right_wide]);
        } else {
            let fallback = self.value(builder, Type::I64);
            builder.jump(merge, &[fallback]);
        }
        self.pool.truncate(saved_diamond);
        builder.switch_to_block(merge);
        builder.seal_block(merge);
        out.push(merge_param);

        if self.cost + callee_info.2 * 4 <= FUNCTION_COST_MAX {
            let pre_cleanup = self.make_cleanup(builder, 0x1003);
            cleanups.push(pre_cleanup);
            let (_, init_val) = self.emit_single_invoke(builder, prng, &callee_info, pre_cleanup, false);
            let init_wide = self.widen(builder, init_val);
            let header = builder.create_block();
            let counter = builder.append_block_param(header, Type::I32);
            let acc = builder.append_block_param(header, Type::I64);
            let body = builder.create_block();
            let exit = builder.create_block();
            let exit_val = builder.append_block_param(exit, Type::I64);
            let zero = builder.iconst(Type::I32, 0);
            builder.jump(header, &[zero, init_wide]);

            builder.switch_to_block(header);
            let limit = builder.iconst(Type::I32, 2);
            let more = builder.icmp(IntCC::Ult, counter, limit);
            builder.brif(more, body, &[], exit, &[acc]);

            let saved_loop = self.pool.len();
            builder.switch_to_block(body);
            builder.seal_block(body);
            let body_cleanup = if prng.chance(500) { shared_cleanup } else { pre_cleanup };
            let (_, step_val) = self.emit_single_invoke(builder, prng, &callee_info, body_cleanup, false);
            let step_wide = self.widen(builder, step_val);
            let next_acc = builder.binary(BinaryOp::Bxor, acc, step_wide);
            let one = builder.iconst(Type::I32, 1);
            let next_counter = builder.binary(BinaryOp::Iadd, counter, one);
            builder.jump(header, &[next_counter, next_acc]);
            builder.seal_block(header);
            self.pool.truncate(saved_loop);

            builder.switch_to_block(exit);
            builder.seal_block(exit);
            out.push(exit_val);
        }

        if self.cost + callee_info.2 * 3 <= FUNCTION_COST_MAX {
            let ft_cond = self.condition(builder);
            let fast_arm = builder.create_block();
            let invoke_arm = builder.create_block();
            let cont = builder.create_block();
            let cont_val = builder.append_block_param(cont, Type::I64);
            builder.brif(ft_cond, fast_arm, &[], invoke_arm, &[]);

            let saved_ft = self.pool.len();
            builder.switch_to_block(fast_arm);
            builder.seal_block(fast_arm);
            let base = self.value(builder, Type::I64);
            builder.jump(cont, &[base]);
            self.pool.truncate(saved_ft);

            builder.switch_to_block(invoke_arm);
            builder.seal_block(invoke_arm);
            let (_, first_val) = self.emit_single_invoke(builder, prng, &callee_info, shared_cleanup, true);
            let first_wide = self.widen(builder, first_val);
            let (_, second_val) = self.emit_single_invoke(builder, prng, &callee_info, shared_cleanup, false);
            let second_wide = self.widen(builder, second_val);
            let combined = builder.binary(BinaryOp::Iadd, first_wide, second_wide);
            builder.jump(cont, &[combined]);
            self.pool.truncate(saved_ft);

            builder.switch_to_block(cont);
            builder.seal_block(cont);
            out.push(cont_val);
        }

        for cleanup in cleanups {
            builder.seal_block(cleanup);
        }
        out
    }
}

fn fill_loop(builder: &mut FunctionBuilder, side: &mut Prng, params: &[Value], mut variants: Option<&mut Prng>) -> Vec<Value> {
    let mut variant = |per_mille: u64| variants.as_mut().is_some_and(|shape| shape.chance(per_mille));
    let uniform = variant(loops::FILL_UNIFORM_PER_MILLE);
    let displaced = variant(300);
    let commuted = variant(300);
    let multiplied = variant(300);
    let shift = side.below(4) as u32;
    let stride = 1u32 << shift;
    let ty = Type::int_of_bytes(stride).expect("power of two up to 8");
    let elements = SLOT_BYTES / stride;
    let slot = builder.create_slot(SLOT_BYTES, 8);
    let base = builder.stack_addr(slot, 0);
    let zero_byte = builder.iconst(Type::I8, 0);
    let length = builder.iconst(Type::I64, u128::from(SLOT_BYTES));
    builder.memset(base, zero_byte, length);
    let source = params.iter().copied().find(|value| {
        let param_ty = builder.body.value_type(*value);
        param_ty.is_int() && param_ty != Type::Ptr
    });
    let raw = match source {
        Some(value) => match builder.body.value_type(value).bits() {
            64 => value,
            bits if bits > 64 => builder.cast(CastOp::Trunc, Type::I64, value),
            _ => builder.cast(CastOp::Zext, Type::I64, value),
        },
        None => builder.iconst(Type::I64, u128::from(side.below(u64::from(elements)))),
    };
    let mask = builder.iconst(Type::I64, u128::from(if displaced { elements / 2 - 1 } else { elements - 1 }));
    let bound = builder.binary(BinaryOp::Band, raw, mask);
    let bits = u128::from(side.next_u64()) & ty.mask();
    let value = builder.iconst(ty, if uniform { (bits & 0xff) * (ty.mask() / 0xff) } else { bits });
    let header = builder.create_block();
    let index = builder.append_block_param(header, Type::I64);
    let body = builder.create_block();
    let exit = builder.create_block();
    let start = builder.iconst(Type::I64, 0);
    builder.jump(header, &[start]);
    builder.switch_to_block(header);
    let more = builder.icmp(IntCC::Ult, index, bound);
    builder.brif(more, body, &[], exit, &[]);
    builder.switch_to_block(body);
    builder.seal_block(body);
    let wide = builder.cast(CastOp::Bitcast, Type::Ptr, index);
    let scaled = if shift == 0 {
        wide
    } else if multiplied {
        let size = builder.iconst(Type::Ptr, u128::from(stride));
        builder.binary(BinaryOp::Imul, wide, size)
    } else {
        let amount = builder.iconst(Type::Ptr, u128::from(shift));
        builder.binary(BinaryOp::Ishl, wide, amount)
    };
    let (left, right) = swap_if(commuted, base, scaled);
    let addr = builder.binary(BinaryOp::Iadd, left, right);
    builder.store(
        MemFlags::aligned(stride),
        value,
        addr,
        if displaced { i32::try_from(stride).expect("small") } else { 0 },
    );
    let one = builder.iconst(Type::I64, 1);
    let (left, right) = swap_if(commuted, index, one);
    let next = builder.binary(BinaryOp::Iadd, left, right);
    builder.jump(header, &[next]);
    builder.seal_block(header);
    builder.switch_to_block(exit);
    builder.seal_block(exit);
    (0..SLOT_BYTES)
        .step_by(8)
        .map(|offset| builder.load(Type::I64, MemFlags::aligned(8), base, i32::try_from(offset).expect("small")))
        .collect()
}
