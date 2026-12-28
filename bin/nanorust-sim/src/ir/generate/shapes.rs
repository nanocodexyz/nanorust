use super::calls::RECURSION_DEPTH_MAX;
use super::loops::{PROMOTED_TRIPS_MAX, SCAN_PAST_WEIGHT_VECOPT_OVERREADS};
use super::peepholes::PEEPHOLE_COST;
use super::{FUNCTION_COST_MAX, FunctionGen, SLOT_BYTES, scalar_bits};
use nanorust_ir::{BinaryOp, Block, FunctionBuilder, IntCC, Type, Value};

pub const SHAPE_SEED_SALT: u64 = 0x7368_6170_6573_0001;
pub const SHAPE_MODULE_PER_MILLE: u64 = 600;
pub const SHAPE_PER_MILLE: u64 = 60;
pub const SHAPE_STEP_COST: u64 = 12;
pub const VARIABLE_LENGTH_BYTES_MAX: u64 = 31;
pub const REGISTER_INTS: [Type; 4] = [Type::I8, Type::I16, Type::I32, Type::I64];
pub const INT_OPS: [BinaryOp; 6] = [
    BinaryOp::Iadd,
    BinaryOp::Isub,
    BinaryOp::Band,
    BinaryOp::Bor,
    BinaryOp::Bxor,
    BinaryOp::Imul,
];
pub const FLAT_PER_MILLE: u64 = 120;
pub const FLAT_HUGE_PER_MILLE: u64 = 300;
pub const FLAT_INSTS: u64 = 90;
pub const FLAT_HUGE_INSTS: u64 = 500;
pub const VARIABLE_LENGTH_PER_MILLE: u64 = 150;
pub const WIDE_ATOMIC_PER_MILLE: u64 = 150;

type Emit<G> = dyn Fn(&mut G, &mut FunctionBuilder);

impl FunctionGen<'_> {
    pub(super) fn shape(&mut self, builder: &mut FunctionBuilder, depth: u32) {
        let loops = u64::from(!self.flat);
        let libc = u64::from(self.libc.is_some());
        let frame = u64::from(!self.big_frame);
        let slot_loop = u64::from(SLOT_BYTES) * SHAPE_STEP_COST;
        let table: &[(u64, u64, &Emit<Self>)] = &[
            (6 * loops, slot_loop, &Self::byte_scan),
            (SCAN_PAST_WEIGHT_VECOPT_OVERREADS * loops, slot_loop, &Self::byte_scan_past),
            (5 * loops, slot_loop, &Self::byte_compare),
            (5 * loops, slot_loop, &Self::reduce_loop),
            (3 * loops, 0, &Self::zero_check),
            (3, PEEPHOLE_COST, &Self::select_slots),
            (3 * loops, 0, &move |this, builder| this.phased_loop(builder, depth)),
            (4 * libc, SHAPE_STEP_COST, &Self::libc_compare),
            (3 * libc, 2 * SHAPE_STEP_COST, &Self::heap),
            (4, PEEPHOLE_COST, &Self::idiom),
            (3 * loops, slot_loop, &Self::range_facts),
            (2, PEEPHOLE_COST, &Self::unreachable_arm),
            (4, PEEPHOLE_COST, &Self::fused),
            (3, RECURSION_DEPTH_MAX * SHAPE_STEP_COST, &Self::const_load),
            (3, 4 * SHAPE_STEP_COST, &Self::record_call),
            (frame, PEEPHOLE_COST, &Self::big_frame),
            (2 * loops, slot_loop, &Self::fill_single),
            (2 * loops, PROMOTED_TRIPS_MAX * SHAPE_STEP_COST, &Self::promoted_cell),
        ];
        let weights: Vec<u64> = table.iter().map(|(weight, _, _)| *weight).collect();
        let (_, cost, emit) = table[self.shape.weighted(&weights)];
        if cost == 0 || self.spend(cost) {
            emit(self, builder);
        }
    }

    pub(super) fn spend(&mut self, units: u64) -> bool {
        let total = self.multiplier * units;
        if self.cost + total > FUNCTION_COST_MAX {
            return false;
        }
        self.cost += total;
        true
    }

    pub(super) fn shape_value(&mut self, builder: &mut FunctionBuilder, ty: Type) -> Value {
        let candidates = self.of_type(builder, ty);
        if candidates.is_empty() || self.shape.chance(200) {
            let bits = scalar_bits(self.shape, ty);
            return builder.iconst(ty, bits);
        }
        candidates[self.shape.index(candidates.len())]
    }

    pub(super) fn shape_condition(&mut self, builder: &mut FunctionBuilder) -> Value {
        let ty = *self.shape.pick(&[Type::I8, Type::I32, Type::I64]);
        let a = self.shape_value(builder, ty);
        let b = self.shape_value(builder, ty);
        let cc = *self.shape.pick(IntCC::ALL);
        builder.icmp(cc, a, b)
    }

    pub(super) fn masked(&mut self, builder: &mut FunctionBuilder, ty: Type, mask: u64) -> Value {
        let raw = self.shape_value(builder, ty);
        let mask = builder.iconst(ty, u128::from(mask));
        builder.binary(BinaryOp::Band, raw, mask)
    }
}

pub(super) fn begin(builder: &mut FunctionBuilder, block: Block) {
    builder.switch_to_block(block);
    builder.seal_block(block);
}

pub(super) fn swap_if<T>(swap: bool, a: T, b: T) -> (T, T) {
    if swap { (b, a) } else { (a, b) }
}

pub(super) fn swapped(cc: IntCC) -> IntCC {
    match cc {
        IntCC::Ult => IntCC::Ugt,
        IntCC::Ugt => IntCC::Ult,
        IntCC::Ule => IntCC::Uge,
        IntCC::Uge => IntCC::Ule,
        IntCC::Slt => IntCC::Sgt,
        IntCC::Sgt => IntCC::Slt,
        IntCC::Sle => IntCC::Sge,
        IntCC::Sge => IntCC::Sle,
        other => other,
    }
}

pub(super) fn inverse(cc: IntCC) -> IntCC {
    match cc {
        IntCC::Eq => IntCC::Ne,
        IntCC::Ne => IntCC::Eq,
        IntCC::Ult => IntCC::Uge,
        IntCC::Uge => IntCC::Ult,
        IntCC::Ule => IntCC::Ugt,
        IntCC::Ugt => IntCC::Ule,
        IntCC::Slt => IntCC::Sge,
        IntCC::Sge => IntCC::Slt,
        IntCC::Sle => IntCC::Sgt,
        IntCC::Sgt => IntCC::Sle,
    }
}
