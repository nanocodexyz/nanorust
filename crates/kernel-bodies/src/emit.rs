use nanorust_ir::{BinaryOp, CastOp, FunctionBuilder, IntCC, Kernel, OverflowOp, Type, UnaryOp, Value};

pub struct Emit<'a> {
    pub b: &'a mut FunctionBuilder,
}

impl Emit<'_> {
    pub fn word(&mut self, value: u64) -> Value {
        self.b.iconst(Type::I64, u128::from(value))
    }

    pub fn add(&mut self, x: Value, y: Value) -> Value {
        self.b.binary(BinaryOp::Iadd, x, y)
    }

    pub fn sub(&mut self, x: Value, y: Value) -> Value {
        self.b.binary(BinaryOp::Isub, x, y)
    }

    pub fn mul(&mut self, x: Value, y: Value) -> Value {
        self.b.binary(BinaryOp::Imul, x, y)
    }

    pub fn mul_high(&mut self, x: Value, y: Value) -> Value {
        self.b.binary(BinaryOp::Umulhi, x, y)
    }

    pub fn mul_wide(&mut self, x: Value, y: Value) -> (Value, Value) {
        (self.mul(x, y), self.mul_high(x, y))
    }

    pub fn udiv(&mut self, x: Value, y: Value) -> Value {
        self.b.binary(BinaryOp::Udiv, x, y)
    }

    pub fn and(&mut self, x: Value, y: Value) -> Value {
        self.b.binary(BinaryOp::Band, x, y)
    }

    pub fn or(&mut self, x: Value, y: Value) -> Value {
        self.b.binary(BinaryOp::Bor, x, y)
    }

    pub fn shl(&mut self, x: Value, y: Value) -> Value {
        self.b.binary(BinaryOp::Ishl, x, y)
    }

    pub fn shr(&mut self, x: Value, y: Value) -> Value {
        self.b.binary(BinaryOp::Ushr, x, y)
    }

    pub fn shl_by(&mut self, x: Value, amount: u64) -> Value {
        let amount = self.word(amount);
        self.shl(x, amount)
    }

    pub fn shr_by(&mut self, x: Value, amount: u64) -> Value {
        let amount = self.word(amount);
        self.shr(x, amount)
    }

    pub fn clz(&mut self, x: Value) -> Value {
        self.b.unary(UnaryOp::Clz, x)
    }

    pub fn ctz(&mut self, x: Value) -> Value {
        self.b.unary(UnaryOp::Ctz, x)
    }

    pub fn cmp(&mut self, cond: IntCC, x: Value, y: Value) -> Value {
        self.b.icmp(cond, x, y)
    }

    pub fn is_nonzero(&mut self, x: Value) -> Value {
        let zero = self.word(0);
        self.cmp(IntCC::Ne, x, zero)
    }

    pub fn both(&mut self, x: Value, y: Value) -> Value {
        self.b.binary(BinaryOp::Band, x, y)
    }

    pub fn either(&mut self, x: Value, y: Value) -> Value {
        self.b.binary(BinaryOp::Bor, x, y)
    }

    pub fn select(&mut self, cond: Value, x: Value, y: Value) -> Value {
        self.b.select(cond, x, y)
    }

    pub fn widen(&mut self, flag: Value) -> Value {
        self.b.cast(CastOp::Zext, Type::I64, flag)
    }

    pub fn when(&mut self, flag: Value, x: Value) -> Value {
        let zero = self.word(0);
        self.select(flag, x, zero)
    }

    pub fn adds(&mut self, x: Value, y: Value) -> (Value, Value) {
        self.b.overflow(OverflowOp::Uadd, x, y)
    }

    pub fn subs(&mut self, x: Value, y: Value) -> (Value, Value) {
        self.b.overflow(OverflowOp::Usub, x, y)
    }

    pub fn wide_at_least(&mut self, high: Value, low: Value, bound_high: Value, bound_low: Value) -> Value {
        let above = self.cmp(IntCC::Ugt, high, bound_high);
        let level = self.cmp(IntCC::Eq, high, bound_high);
        let low_at_least = self.cmp(IntCC::Uge, low, bound_low);
        let tie = self.both(level, low_at_least);
        self.either(above, tie)
    }

    pub fn kernel(&mut self, kernel: Kernel, args: &[Value]) -> Vec<Value> {
        self.b.kernel(kernel, args)
    }
}
