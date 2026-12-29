use nanorust_index::{IndexSlice, IndexVec};
use nanorust_ir::{
    BinaryOp, Block, Callee, CastOp, DataId, DataInit, FloatCC, FuncId, InstData, IntCC, Linkage, Module, OverflowOp, RmwOp, StackSlot,
    SymbolRef, Type, UnaryOp, Value,
};
use std::collections::BTreeMap;
use std::fmt;

pub const CALL_DEPTH_MAX: u32 = 2048;
pub const ADDRESS_BASE: u64 = 0x1_0000;
pub const REGION_BYTES_MAX: u64 = 1 << 32;
pub const MEMORY_BYTES_MAX: u64 = 1 << 34;
pub const REGION_GAP_BYTES: u64 = 64;

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Trap {
    OutOfBounds { addr: u64, len: u64 },
    Misaligned { addr: u64, align: u32 },
    Overlap { dst: u64, src: u64, len: u64 },
    DivideByZero,
    DivideOverflow,
    Unreachable,
    Trap,
    StackOverflow,
    OutOfFuel,
    OutOfMemory { size: u64 },
    BadFree { addr: u64 },
    NotAFunction { addr: u64 },
    ImportMissing { name: String },
    ImportData { name: String },
    SignatureMismatch { name: String },
    Unwind { exception: u64 },
    Exit { code: i32 },
    Abort,
}

impl fmt::Display for Trap {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for Trap {}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RegionKind {
    Data,
    Stack,
    Heap,
    Func(FuncId),
}

#[derive(Clone, Debug)]
pub struct Region {
    pub bytes: Vec<u8>,
    pub kind: RegionKind,
}

#[derive(Clone, Debug, Default)]
pub struct Memory {
    regions: BTreeMap<u64, Region>,
    next: u64,
    live_bytes: u64,
}

impl Memory {
    pub fn new() -> Memory {
        Memory {
            regions: BTreeMap::new(),
            next: ADDRESS_BASE,
            live_bytes: 0,
        }
    }

    pub fn alloc(&mut self, size: u64, align: u64, kind: RegionKind) -> Result<u64, Trap> {
        assert!(align.is_power_of_two(), "allocation alignment must be a power of two");
        if size > REGION_BYTES_MAX || self.live_bytes + size > MEMORY_BYTES_MAX {
            return Err(Trap::OutOfMemory { size });
        }
        let align = align.max(16);
        let base = self.next.div_ceil(align) * align;
        self.next = base + size.max(1) + REGION_GAP_BYTES;
        self.live_bytes += size;
        self.regions.insert(
            base,
            Region {
                bytes: vec![0; size as usize],
                kind,
            },
        );
        Ok(base)
    }

    pub fn free(&mut self, addr: u64, kind: RegionKind) -> Result<(), Trap> {
        match self.regions.get(&addr) {
            Some(region) if region.kind == kind => {}
            _ => return Err(Trap::BadFree { addr }),
        }
        let region = self.regions.remove(&addr).expect("checked above");
        self.live_bytes -= region.bytes.len() as u64;
        Ok(())
    }

    pub fn region_at(&self, addr: u64) -> Option<(u64, &Region)> {
        let (base, region) = self.regions.range(..=addr).next_back()?;
        Some((*base, region))
    }

    pub fn region_size(&self, addr: u64) -> Option<u64> {
        self.regions.get(&addr).map(|region| region.bytes.len() as u64)
    }

    fn locate(&self, addr: u64, len: u64) -> Result<(u64, usize), Trap> {
        let out = Trap::OutOfBounds { addr, len };
        let Some((base, region)) = self.regions.range(..=addr).next_back() else {
            return Err(out);
        };
        if matches!(region.kind, RegionKind::Func(_)) {
            return Err(out);
        }
        let offset = addr - base;
        if offset.checked_add(len).is_none_or(|end| end > region.bytes.len() as u64) {
            return Err(out);
        }
        Ok((*base, offset as usize))
    }

    pub fn read(&self, addr: u64, len: u64) -> Result<&[u8], Trap> {
        if len == 0 {
            return Ok(&[]);
        }
        let (base, offset) = self.locate(addr, len)?;
        let region = &self.regions[&base];
        Ok(&region.bytes[offset..offset + len as usize])
    }

    pub fn write(&mut self, addr: u64, bytes: &[u8]) -> Result<(), Trap> {
        if bytes.is_empty() {
            return Ok(());
        }
        let (base, offset) = self.locate(addr, bytes.len() as u64)?;
        let region = self.regions.get_mut(&base).expect("located region");
        region.bytes[offset..offset + bytes.len()].copy_from_slice(bytes);
        Ok(())
    }

    pub fn read_uint(&self, addr: u64, bytes: u32) -> Result<u128, Trap> {
        let data = self.read(addr, u64::from(bytes))?;
        let mut buffer = [0u8; 16];
        buffer[..data.len()].copy_from_slice(data);
        Ok(u128::from_le_bytes(buffer))
    }

    pub fn write_uint(&mut self, addr: u64, bytes: u32, value: u128) -> Result<(), Trap> {
        let buffer = value.to_le_bytes();
        self.write(addr, &buffer[..bytes as usize])
    }

    pub fn read_cstr(&self, addr: u64, len_max: u64) -> Result<Vec<u8>, Trap> {
        let mut out = Vec::new();
        for index in 0..len_max {
            let byte = self.read(addr + index, 1)?[0];
            if byte == 0 {
                return Ok(out);
            }
            out.push(byte);
        }
        Err(Trap::OutOfBounds { addr, len: len_max })
    }
}

pub trait Host {
    fn call(&mut self, memory: &mut Memory, name: &str, args: &[u128]) -> Result<Vec<u128>, Trap>;
}

#[derive(Clone, Debug, Default)]
pub struct BasicHost {
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

pub const CSTR_BYTES_MAX: u64 = 1 << 20;

impl Host for BasicHost {
    fn call(&mut self, memory: &mut Memory, name: &str, args: &[u128]) -> Result<Vec<u128>, Trap> {
        let arg = |index: usize| -> Result<u64, Trap> {
            args.get(index)
                .map(|value| *value as u64)
                .ok_or(Trap::SignatureMismatch { name: name.to_string() })
        };
        match name {
            "malloc" => Ok(vec![u128::from(memory.alloc(arg(0)?, 16, RegionKind::Heap)?)]),
            "calloc" => {
                let size = arg(0)?.checked_mul(arg(1)?).ok_or(Trap::OutOfMemory { size: u64::MAX })?;
                Ok(vec![u128::from(memory.alloc(size, 16, RegionKind::Heap)?)])
            }
            "aligned_alloc" => Ok(vec![u128::from(memory.alloc(
                arg(1)?,
                arg(0)?.max(1).next_power_of_two(),
                RegionKind::Heap,
            )?)]),
            "posix_memalign" => {
                let addr = memory.alloc(arg(2)?, arg(1)?.max(1).next_power_of_two(), RegionKind::Heap)?;
                memory.write_uint(arg(0)?, 8, u128::from(addr))?;
                Ok(vec![0])
            }
            "realloc" => {
                let old = arg(0)?;
                let size = arg(1)?;
                let addr = memory.alloc(size, 16, RegionKind::Heap)?;
                if old != 0 {
                    let old_size = memory.region_size(old).ok_or(Trap::BadFree { addr: old })?;
                    let bytes = memory.read(old, old_size.min(size))?.to_vec();
                    memory.write(addr, &bytes)?;
                    memory.free(old, RegionKind::Heap)?;
                }
                Ok(vec![u128::from(addr)])
            }
            "free" => {
                let addr = arg(0)?;
                if addr != 0 {
                    memory.free(addr, RegionKind::Heap)?;
                }
                Ok(vec![])
            }
            "memcmp" | "bcmp" => {
                let len = arg(2)?;
                let a = memory.read(arg(0)?, len)?.to_vec();
                let b = memory.read(arg(1)?, len)?;
                let order = a.as_slice().cmp(b) as i32;
                Ok(vec![u128::from(order as u32)])
            }
            "strlen" => Ok(vec![memory.read_cstr(arg(0)?, CSTR_BYTES_MAX)?.len() as u128]),
            "write" => {
                let fd = arg(0)? as u32;
                let bytes = memory.read(arg(1)?, arg(2)?)?.to_vec();
                match fd {
                    1 => self.stdout.extend_from_slice(&bytes),
                    2 => self.stderr.extend_from_slice(&bytes),
                    _ => return Ok(vec![u128::from(u64::MAX)]),
                }
                Ok(vec![bytes.len() as u128])
            }
            "puts" => {
                let bytes = memory.read_cstr(arg(0)?, CSTR_BYTES_MAX)?;
                self.stdout.extend_from_slice(&bytes);
                self.stdout.push(b'\n');
                Ok(vec![0])
            }
            "putchar" => {
                self.stdout.push(arg(0)? as u8);
                Ok(vec![args[0]])
            }
            "exit" | "_exit" => Err(Trap::Exit { code: arg(0)? as i32 }),
            "abort" => Err(Trap::Abort),
            _ => Err(Trap::ImportMissing { name: name.to_string() }),
        }
    }
}

pub struct Interp<'m, H: Host> {
    pub module: &'m Module,
    pub memory: Memory,
    pub host: H,
    pub fuel: u64,
    data_addrs: IndexVec<DataId, u64>,
    func_addrs: IndexVec<FuncId, u64>,
    addr_funcs: BTreeMap<u64, FuncId>,
    depth: u32,
}

fn sx(ty: Type, value: u128) -> i128 {
    ty.sign_extend(value)
}

fn mul_wide(a: u128, b: u128) -> (u128, u128) {
    let mask = u128::from(u64::MAX);
    let (a_lo, a_hi) = (a & mask, a >> 64);
    let (b_lo, b_hi) = (b & mask, b >> 64);
    let lo_lo = a_lo * b_lo;
    let hi_lo = a_hi * b_lo;
    let lo_hi = a_lo * b_hi;
    let hi_hi = a_hi * b_hi;
    let cross = (lo_lo >> 64) + (hi_lo & mask) + (lo_hi & mask);
    let lo = (lo_lo & mask) | (cross << 64);
    let hi = hi_hi + (hi_lo >> 64) + (lo_hi >> 64) + (cross >> 64);
    (lo, hi)
}

fn mulhi(ty: Type, a: u128, b: u128, signed: bool) -> u128 {
    let bits = ty.bits();
    if bits < 128 {
        if signed {
            let product = sx(ty, a) * sx(ty, b);
            return ((product >> bits) as u128) & ty.mask();
        }
        return (a * b) >> bits;
    }
    let (_, hi) = mul_wide(a, b);
    if !signed {
        return hi;
    }
    let mut hi = hi;
    if (a as i128) < 0 {
        hi = hi.wrapping_sub(b);
    }
    if (b as i128) < 0 {
        hi = hi.wrapping_sub(a);
    }
    hi
}

fn f32_of(bits: u128) -> f32 {
    f32::from_bits(bits as u32)
}

fn f64_of(bits: u128) -> f64 {
    f64::from_bits(bits as u64)
}

fn float_unary(ty: Type, op: UnaryOp, value: u128) -> u128 {
    if ty == Type::F32 {
        let x = f32_of(value);
        let r = match op {
            UnaryOp::Fneg => -x,
            UnaryOp::Fabs => x.abs(),
            UnaryOp::Sqrt => x.sqrt(),
            UnaryOp::Floor => x.floor(),
            UnaryOp::Ceil => x.ceil(),
            UnaryOp::Ftrunc => x.trunc(),
            UnaryOp::Nearest => x.round_ties_even(),
            _ => unreachable!("integer op on float"),
        };
        return u128::from(r.to_bits());
    }
    let x = f64_of(value);
    let r = match op {
        UnaryOp::Fneg => -x,
        UnaryOp::Fabs => x.abs(),
        UnaryOp::Sqrt => x.sqrt(),
        UnaryOp::Floor => x.floor(),
        UnaryOp::Ceil => x.ceil(),
        UnaryOp::Ftrunc => x.trunc(),
        UnaryOp::Nearest => x.round_ties_even(),
        _ => unreachable!("integer op on float"),
    };
    u128::from(r.to_bits())
}

fn int_unary(ty: Type, op: UnaryOp, value: u128) -> u128 {
    let bits = ty.bits();
    let mask = ty.mask();
    let r = match op {
        UnaryOp::Ineg => 0u128.wrapping_sub(value),
        UnaryOp::Bnot => !value,
        UnaryOp::Clz => {
            if value == 0 {
                u128::from(bits)
            } else {
                u128::from(value.leading_zeros() - (128 - bits))
            }
        }
        UnaryOp::Ctz => {
            if value == 0 {
                u128::from(bits)
            } else {
                u128::from(value.trailing_zeros())
            }
        }
        UnaryOp::Popcnt => u128::from(value.count_ones()),
        UnaryOp::Bswap => value.swap_bytes() >> (128 - bits),
        UnaryOp::Bitrev => value.reverse_bits() >> (128 - bits),
        _ => unreachable!("float op on integer"),
    };
    r & mask
}

fn float_binary(ty: Type, op: BinaryOp, a: u128, b: u128) -> u128 {
    if ty == Type::F32 {
        let (x, y) = (f32_of(a), f32_of(b));
        let r = match op {
            BinaryOp::Fadd => x + y,
            BinaryOp::Fsub => x - y,
            BinaryOp::Fmul => x * y,
            BinaryOp::Fdiv => x / y,
            BinaryOp::Frem => x % y,
            BinaryOp::Fmin => x.min(y),
            BinaryOp::Fmax => x.max(y),
            BinaryOp::Fcopysign => x.copysign(y),
            _ => unreachable!("integer op on float"),
        };
        return u128::from(r.to_bits());
    }
    let (x, y) = (f64_of(a), f64_of(b));
    let r = match op {
        BinaryOp::Fadd => x + y,
        BinaryOp::Fsub => x - y,
        BinaryOp::Fmul => x * y,
        BinaryOp::Fdiv => x / y,
        BinaryOp::Frem => x % y,
        BinaryOp::Fmin => x.min(y),
        BinaryOp::Fmax => x.max(y),
        BinaryOp::Fcopysign => x.copysign(y),
        _ => unreachable!("integer op on float"),
    };
    u128::from(r.to_bits())
}

fn int_binary(ty: Type, amount_ty: Type, op: BinaryOp, a: u128, b: u128) -> Result<u128, Trap> {
    let bits = ty.bits();
    let mask = ty.mask();
    let r = match op {
        BinaryOp::Iadd => a.wrapping_add(b),
        BinaryOp::Isub => a.wrapping_sub(b),
        BinaryOp::Imul => a.wrapping_mul(b),
        BinaryOp::Umulhi => mulhi(ty, a, b, false),
        BinaryOp::Smulhi => mulhi(ty, a, b, true),
        BinaryOp::Udiv | BinaryOp::Urem => {
            if b == 0 {
                return Err(Trap::DivideByZero);
            }
            if op == BinaryOp::Udiv { a / b } else { a % b }
        }
        BinaryOp::Sdiv | BinaryOp::Srem => {
            if b == 0 {
                return Err(Trap::DivideByZero);
            }
            let (x, y) = (sx(ty, a), sx(ty, b));
            let min = if bits == 128 { i128::MIN } else { -(1i128 << (bits - 1)) };
            if x == min && y == -1 {
                return Err(Trap::DivideOverflow);
            }
            (if op == BinaryOp::Sdiv { x / y } else { x % y }) as u128
        }
        BinaryOp::Band => a & b,
        BinaryOp::Bor => a | b,
        BinaryOp::Bxor => a ^ b,
        BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr | BinaryOp::Rotl | BinaryOp::Rotr => {
            let amount = ((b & amount_ty.mask()) % u128::from(bits)) as u32;
            match op {
                BinaryOp::Ishl => a << amount,
                BinaryOp::Ushr => a >> amount,
                BinaryOp::Sshr => (sx(ty, a) >> amount) as u128,
                BinaryOp::Rotl if amount == 0 => a,
                BinaryOp::Rotr if amount == 0 => a,
                BinaryOp::Rotl => (a << amount) | (a >> (bits - amount)),
                _ => (a >> amount) | (a << (bits - amount)),
            }
        }
        _ => unreachable!("float op on integer"),
    };
    Ok(r & mask)
}

fn overflow(ty: Type, op: OverflowOp, a: u128, b: u128) -> (u128, bool) {
    let bits = ty.bits();
    let mask = ty.mask();
    let (x, y) = (sx(ty, a), sx(ty, b));
    let min = if bits == 128 { i128::MIN } else { -(1i128 << (bits - 1)) };
    let max = if bits == 128 { i128::MAX } else { (1i128 << (bits - 1)) - 1 };
    match op {
        OverflowOp::Uadd => {
            let (r, carry) = a.overflowing_add(b);
            (r & mask, carry || r > mask)
        }
        OverflowOp::Usub => (a.wrapping_sub(b) & mask, b > a),
        OverflowOp::Umul => {
            let (lo, hi) = mul_wide(a, b);
            (lo & mask, hi != 0 || lo > mask)
        }
        OverflowOp::Sadd => {
            let (r, wrapped) = x.overflowing_add(y);
            (r as u128 & mask, wrapped || r < min || r > max)
        }
        OverflowOp::Ssub => {
            let (r, wrapped) = x.overflowing_sub(y);
            (r as u128 & mask, wrapped || r < min || r > max)
        }
        OverflowOp::Smul => {
            let (r, wrapped) = x.overflowing_mul(y);
            (r as u128 & mask, wrapped || r < min || r > max)
        }
    }
}

fn icmp(ty: Type, cond: IntCC, a: u128, b: u128) -> bool {
    let (x, y) = (sx(ty, a), sx(ty, b));
    match cond {
        IntCC::Eq => a == b,
        IntCC::Ne => a != b,
        IntCC::Slt => x < y,
        IntCC::Sle => x <= y,
        IntCC::Sgt => x > y,
        IntCC::Sge => x >= y,
        IntCC::Ult => a < b,
        IntCC::Ule => a <= b,
        IntCC::Ugt => a > b,
        IntCC::Uge => a >= b,
    }
}

fn fcmp(ty: Type, cond: FloatCC, a: u128, b: u128) -> bool {
    let (x, y) = if ty == Type::F32 {
        (f64::from(f32_of(a)), f64::from(f32_of(b)))
    } else {
        (f64_of(a), f64_of(b))
    };
    let unordered = x.is_nan() || y.is_nan();
    match cond {
        FloatCC::Oeq => x == y,
        FloatCC::One => !unordered && x != y,
        FloatCC::Olt => x < y,
        FloatCC::Ole => x <= y,
        FloatCC::Ogt => x > y,
        FloatCC::Oge => x >= y,
        FloatCC::Ueq => unordered || x == y,
        FloatCC::Une => x != y,
        FloatCC::Ult => unordered || x < y,
        FloatCC::Ule => unordered || x <= y,
        FloatCC::Ugt => unordered || x > y,
        FloatCC::Uge => unordered || x >= y,
        FloatCC::Ord => !unordered,
        FloatCC::Uno => unordered,
    }
}

fn cast(op: CastOp, from: Type, to: Type, value: u128) -> u128 {
    match op {
        CastOp::Zext | CastOp::Bitcast => value,
        CastOp::Sext => sx(from, value) as u128 & to.mask(),
        CastOp::Trunc => value & to.mask(),
        CastOp::Fpromote => u128::from(f64::from(f32_of(value)).to_bits()),
        CastOp::Fdemote => u128::from((f64_of(value) as f32).to_bits()),
        CastOp::FtoUSat | CastOp::FtoSSat => {
            let x = if from == Type::F32 {
                f64::from(f32_of(value))
            } else {
                f64_of(value)
            };
            let signed = op == CastOp::FtoSSat;
            let r: u128 = match (to.bits(), signed) {
                (8, false) => u128::from(x as u8),
                (16, false) => u128::from(x as u16),
                (32, false) => u128::from(x as u32),
                (64, false) => u128::from(x as u64),
                (128, false) => x as u128,
                (8, true) => (x as i8) as u128,
                (16, true) => (x as i16) as u128,
                (32, true) => (x as i32) as u128,
                (64, true) => (x as i64) as u128,
                _ => (x as i128) as u128,
            };
            r & to.mask()
        }
        CastOp::UtoF | CastOp::StoF => {
            let signed = op == CastOp::StoF;
            if to == Type::F32 {
                let r = if signed { sx(from, value) as f32 } else { value as f32 };
                u128::from(r.to_bits())
            } else {
                let r = if signed { sx(from, value) as f64 } else { value as f64 };
                u128::from(r.to_bits())
            }
        }
    }
}

fn rmw(ty: Type, op: RmwOp, old: u128, operand: u128) -> u128 {
    let r = match op {
        RmwOp::Xchg => operand,
        RmwOp::Add => old.wrapping_add(operand),
        RmwOp::Sub => old.wrapping_sub(operand),
        RmwOp::And => old & operand,
        RmwOp::Nand => !(old & operand),
        RmwOp::Or => old | operand,
        RmwOp::Xor => old ^ operand,
        RmwOp::Smax => {
            if sx(ty, old) >= sx(ty, operand) {
                old
            } else {
                operand
            }
        }
        RmwOp::Smin => {
            if sx(ty, old) <= sx(ty, operand) {
                old
            } else {
                operand
            }
        }
        RmwOp::Umax => old.max(operand),
        RmwOp::Umin => old.min(operand),
    };
    r & ty.mask()
}

fn check_align(addr: u64, align: u32) -> Result<(), Trap> {
    if !addr.is_multiple_of(u64::from(align)) {
        return Err(Trap::Misaligned { addr, align });
    }
    Ok(())
}

enum Flow {
    Next(Block, Vec<u128>),
    Return(Vec<u128>),
    TailCall(Callee, Vec<u128>),
}

impl<'m, H: Host> Interp<'m, H> {
    pub fn new(module: &'m Module, host: H, fuel: u64) -> Result<Interp<'m, H>, Trap> {
        let mut memory = Memory::new();
        let mut func_addrs = IndexVec::with_capacity(module.funcs.len());
        let mut addr_funcs = BTreeMap::new();
        for func in module.funcs.indices() {
            let addr = memory.alloc(0, 16, RegionKind::Func(func))?;
            func_addrs.push(addr);
            addr_funcs.insert(addr, func);
        }
        let mut data_addrs = IndexVec::from_elem_n(0u64, module.datas.len());
        for (index, data) in module.datas.iter_enumerated() {
            if matches!(data.init, Some(DataInit::Alias(_))) {
                continue;
            }
            let size = data.init.as_ref().map_or(0, |init| init.size());
            data_addrs[index] = memory.alloc(size, u64::from(data.align), RegionKind::Data)?;
        }
        for (index, data) in module.datas.iter_enumerated() {
            if matches!(data.init, Some(DataInit::Alias(_))) {
                let target = module.resolve_data_alias(index);
                data_addrs[index] = data_addrs[target];
            }
        }
        for (index, data) in module.datas.iter_enumerated() {
            if let Some(DataInit::Bytes { bytes, relocs }) = &data.init {
                let base = data_addrs[index];
                memory.write(base, bytes)?;
                for reloc in relocs {
                    let target = match reloc.target {
                        SymbolRef::Func(func) => func_addrs[func],
                        SymbolRef::Data(data) => data_addrs[data],
                    };
                    let value = target.wrapping_add(reloc.addend as u64);
                    memory.write_uint(base + u64::from(reloc.offset), 8, u128::from(value))?;
                }
            }
        }
        Ok(Interp {
            module,
            memory,
            host,
            fuel,
            data_addrs,
            func_addrs,
            addr_funcs,
            depth: 0,
        })
    }

    pub fn func_addr(&self, func: FuncId) -> u64 {
        self.func_addrs[func]
    }

    pub fn data_addr(&self, data: DataId) -> u64 {
        self.data_addrs[data]
    }

    pub fn call_by_name(&mut self, name: &str, args: &[u128]) -> Result<Vec<u128>, Trap> {
        let func = self
            .module
            .func_by_name(name)
            .ok_or(Trap::ImportMissing { name: name.to_string() })?;
        self.call(func, args)
    }

    pub fn call(&mut self, mut func: FuncId, args: &[u128]) -> Result<Vec<u128>, Trap> {
        let mut cur_args = args.to_vec();
        let mut entered = false;
        loop {
            let function = self.module.func(func);
            if cur_args.len() != function.sig.params.len() {
                if entered {
                    self.depth -= 1;
                }
                return Err(Trap::SignatureMismatch {
                    name: function.name.clone(),
                });
            }
            let Some(body) = &function.body else {
                assert!(function.linkage == Linkage::Import, "function without body must be an import");
                let results = self.host.call(&mut self.memory, &function.name, &cur_args);
                if entered {
                    self.depth -= 1;
                }
                let results = results?;
                if results.len() != function.sig.returns.len() {
                    return Err(Trap::SignatureMismatch {
                        name: function.name.clone(),
                    });
                }
                let masked = results
                    .iter()
                    .zip(&function.sig.returns)
                    .map(|(value, param)| value & param.ty.mask())
                    .collect();
                return Ok(masked);
            };
            if !entered {
                if self.depth >= CALL_DEPTH_MAX {
                    return Err(Trap::StackOverflow);
                }
                self.depth += 1;
                entered = true;
            }
            let mut slots = IndexVec::with_capacity(body.slots.len());
            for slot in &body.slots {
                match self.memory.alloc(u64::from(slot.size), u64::from(slot.align), RegionKind::Stack) {
                    Ok(addr) => {
                        slots.push(addr);
                    }
                    Err(err) => {
                        for addr in slots {
                            self.memory.free(addr, RegionKind::Stack).expect("stack slot freed once");
                        }
                        self.depth -= 1;
                        return Err(err);
                    }
                }
            }
            let outcome = self.run_body(func, &slots, &cur_args);
            for addr in slots {
                self.memory.free(addr, RegionKind::Stack).expect("stack slot freed once");
            }
            match outcome {
                Ok(Flow::Return(results)) => {
                    self.depth -= 1;
                    return Ok(results);
                }
                Ok(Flow::TailCall(callee, next_args)) => match callee {
                    Callee::Direct(next_func) => {
                        func = next_func;
                        cur_args = next_args;
                    }
                    Callee::Indirect(_) => {
                        let addr = next_args[0] as u64;
                        let Some(next_func) = self.addr_funcs.get(&addr).copied() else {
                            self.depth -= 1;
                            return Err(Trap::NotAFunction { addr });
                        };
                        func = next_func;
                        cur_args = next_args[1..].to_vec();
                    }
                },
                Ok(Flow::Next(_, _)) => unreachable!("run_body never returns Flow::Next"),
                Err(err) => {
                    self.depth -= 1;
                    return Err(err);
                }
            }
        }
    }

    fn run_body(&mut self, func: FuncId, slots: &IndexSlice<StackSlot, u64>, args: &[u128]) -> Result<Flow, Trap> {
        let module = self.module;
        let body = module.func(func).body.as_ref().expect("body");
        let mut values = IndexVec::from_elem_n(0u128, body.values.len());
        let mut block = body.entry();
        let mut incoming: Vec<u128> = args.to_vec();
        loop {
            for (param, value) in body.block_params(block).iter().zip(&incoming) {
                values[*param] = *value;
            }
            let mut flow: Option<Flow> = None;
            for inst in &body.blocks[block].insts {
                if self.fuel == 0 {
                    return Err(Trap::OutOfFuel);
                }
                self.fuel -= 1;
                let get = |values: &IndexVec<Value, u128>, value: Value| values[value];
                let ty_of = |value: Value| body.value_type(value);
                let results = body.inst_results(*inst);
                let data = body.insts[*inst];
                let set1 = |values: &mut IndexVec<Value, u128>, value: u128| values[results[0]] = value;
                match data {
                    InstData::Iconst { imm, .. } => set1(&mut values, imm),
                    InstData::Fconst { bits, .. } => set1(&mut values, u128::from(bits)),
                    InstData::Unary { op, arg } => {
                        let ty = ty_of(arg);
                        let a = get(&values, arg);
                        let r = if op.is_float() {
                            float_unary(ty, op, a)
                        } else {
                            int_unary(ty, op, a)
                        };
                        set1(&mut values, r);
                    }
                    InstData::Binary { op, args } => {
                        let ty = ty_of(args[0]);
                        let (a, b) = (get(&values, args[0]), get(&values, args[1]));
                        let r = if op.is_float() {
                            float_binary(ty, op, a, b)
                        } else {
                            int_binary(ty, ty_of(args[1]), op, a, b)?
                        };
                        set1(&mut values, r);
                    }
                    InstData::Overflow { op, args } => {
                        let (r, flag) = overflow(ty_of(args[0]), op, get(&values, args[0]), get(&values, args[1]));
                        values[results[0]] = r;
                        values[results[1]] = u128::from(flag);
                    }
                    InstData::Icmp { cond, args } => {
                        let r = icmp(ty_of(args[0]), cond, get(&values, args[0]), get(&values, args[1]));
                        set1(&mut values, u128::from(r));
                    }
                    InstData::Fcmp { cond, args } => {
                        let r = fcmp(ty_of(args[0]), cond, get(&values, args[0]), get(&values, args[1]));
                        set1(&mut values, u128::from(r));
                    }
                    InstData::Select { args } => {
                        let r = if get(&values, args[0]) != 0 {
                            get(&values, args[1])
                        } else {
                            get(&values, args[2])
                        };
                        set1(&mut values, r);
                    }
                    InstData::Cast { op, to, arg } => {
                        let r = cast(op, ty_of(arg), to, get(&values, arg));
                        set1(&mut values, r);
                    }
                    InstData::Load { ty, flags, offset, addr } => {
                        let at = (get(&values, addr) as u64).wrapping_add(offset as i64 as u64);
                        check_align(at, flags.align())?;
                        let r = self.memory.read_uint(at, ty.bytes())?;
                        set1(&mut values, r);
                    }
                    InstData::Store { flags, offset, args } => {
                        let at = (get(&values, args[1]) as u64).wrapping_add(offset as i64 as u64);
                        check_align(at, flags.align())?;
                        self.memory.write_uint(at, ty_of(args[0]).bytes(), get(&values, args[0]))?;
                    }
                    InstData::StackAddr { slot, offset } => {
                        set1(&mut values, u128::from(slots[slot].wrapping_add(offset as i64 as u64)));
                    }
                    InstData::FuncAddr { func } => set1(&mut values, u128::from(self.func_addrs[func])),
                    InstData::DataAddr { data, offset } => {
                        let addr = self.data_addr_checked(data)?;
                        set1(&mut values, u128::from(addr.wrapping_add(offset as i64 as u64)));
                    }
                    InstData::TlsAddr { data } => {
                        let addr = self.data_addr_checked(data)?;
                        set1(&mut values, u128::from(addr));
                    }
                    InstData::Call { callee, args } => {
                        let list: Vec<u128> = body.list(args).iter().map(|value| get(&values, *value)).collect();
                        let returned = self.call_callee(callee, &list)?;
                        for (value, r) in results.iter().zip(returned) {
                            values[*value] = r;
                        }
                    }
                    InstData::TailCall { callee, args } => {
                        let list: Vec<u128> = body.list(args).iter().map(|value| get(&values, *value)).collect();
                        flow = Some(Flow::TailCall(callee, list));
                    }
                    InstData::Memcpy { args } | InstData::Memmove { args } => {
                        let (dst, src, len) = (
                            get(&values, args[0]) as u64,
                            get(&values, args[1]) as u64,
                            get(&values, args[2]) as u64,
                        );
                        let overlap = dst < src.wrapping_add(len) && src < dst.wrapping_add(len) && len > 0;
                        if overlap && matches!(data, InstData::Memcpy { .. }) {
                            return Err(Trap::Overlap { dst, src, len });
                        }
                        let bytes = self.memory.read(src, len)?.to_vec();
                        self.memory.write(dst, &bytes)?;
                    }
                    InstData::Memset { args } => {
                        let (dst, byte, len) = (
                            get(&values, args[0]) as u64,
                            get(&values, args[1]) as u8,
                            get(&values, args[2]) as u64,
                        );
                        self.memory.read(dst, len)?;
                        let bytes = vec![byte; len as usize];
                        self.memory.write(dst, &bytes)?;
                    }
                    InstData::AtomicLoad { ty, addr, .. } => {
                        let at = get(&values, addr) as u64;
                        check_align(at, ty.bytes())?;
                        let r = self.memory.read_uint(at, ty.bytes())?;
                        set1(&mut values, r);
                    }
                    InstData::AtomicStore { args, .. } => {
                        let at = get(&values, args[1]) as u64;
                        let ty = ty_of(args[0]);
                        check_align(at, ty.bytes())?;
                        self.memory.write_uint(at, ty.bytes(), get(&values, args[0]))?;
                    }
                    InstData::AtomicRmw { ty, op, args, .. } => {
                        let at = get(&values, args[0]) as u64;
                        check_align(at, ty.bytes())?;
                        let old = self.memory.read_uint(at, ty.bytes())?;
                        self.memory.write_uint(at, ty.bytes(), rmw(ty, op, old, get(&values, args[1])))?;
                        set1(&mut values, old);
                    }
                    InstData::AtomicCas { ty, args, .. } => {
                        let at = get(&values, args[0]) as u64;
                        check_align(at, ty.bytes())?;
                        let old = self.memory.read_uint(at, ty.bytes())?;
                        let success = old == get(&values, args[1]);
                        if success {
                            self.memory.write_uint(at, ty.bytes(), get(&values, args[2]))?;
                        }
                        values[results[0]] = old;
                        values[results[1]] = u128::from(success);
                    }
                    InstData::Fence { .. } => {}
                    InstData::Jump { dest } => {
                        flow = Some(self.take_edge(body, &values, dest));
                    }
                    InstData::Brif {
                        cond,
                        then_dest,
                        else_dest,
                    } => {
                        let dest = if get(&values, cond) != 0 { then_dest } else { else_dest };
                        flow = Some(self.take_edge(body, &values, dest));
                    }
                    InstData::Switch { arg, table } => {
                        let key = get(&values, arg);
                        let data = &body.jump_tables[table];
                        let dest = match data.cases.binary_search_by_key(&key, |case| case.0) {
                            Ok(index) => data.cases[index].1,
                            Err(_) => data.default,
                        };
                        flow = Some(self.take_edge(body, &values, dest));
                    }
                    InstData::Return { args } => {
                        let list: Vec<u128> = body.list(args).iter().map(|value| get(&values, *value)).collect();
                        flow = Some(Flow::Return(list));
                    }
                    InstData::Unreachable => return Err(Trap::Unreachable),
                    InstData::Trap => return Err(Trap::Trap),
                    InstData::Vector { op, lanes, args } => {
                        let r = op.eval(lanes, get(&values, args[0]), get(&values, args[1]));
                        set1(&mut values, r);
                    }
                    InstData::VectorShift { op, lanes, args } => {
                        let amount = get(&values, args[1]) & ty_of(args[1]).mask();
                        {
                            let r = op.eval(lanes, get(&values, args[0]), amount);
                            set1(&mut values, r);
                        }
                    }
                    InstData::Splat { lanes, arg } => {
                        let lane = get(&values, arg);
                        let mut out = 0u128;
                        for index in 0..lanes.count() {
                            out = lanes.set(out, index, lane);
                        }
                        set1(&mut values, out);
                    }
                    InstData::ExtractLane { lanes, lane, arg } => {
                        let r = lanes.get(get(&values, arg), u32::from(lane));
                        set1(&mut values, r);
                    }
                    InstData::InsertLane { lanes, lane, args } => {
                        let r = lanes.set(get(&values, args[0]), u32::from(lane), get(&values, args[1]));
                        set1(&mut values, r);
                    }
                    InstData::Shuffle { args, mask } => {
                        let r = nanorust_ir::shuffle(get(&values, args[0]), get(&values, args[1]), &body.shuffles[mask as usize]);
                        set1(&mut values, r);
                    }
                    InstData::Movemask { lanes, arg } => {
                        let vector = get(&values, arg);
                        let mut out = 0u128;
                        for index in 0..lanes.count() {
                            out |= (lanes.get(vector, index) >> (lanes.lane_bits() - 1)) << index;
                        }
                        set1(&mut values, out);
                    }
                    InstData::VectorReduce { op, lanes, arg } => {
                        let r = op.eval(lanes, get(&values, arg));
                        set1(&mut values, r);
                    }
                    InstData::Arm { op, args } => {
                        let operands: Vec<u128> = body.list(args).iter().map(|value| get(&values, *value)).collect();
                        set1(&mut values, op.eval(&operands));
                    }
                    InstData::X86 { op, imm, args } => {
                        let operands: Vec<u128> = body.list(args).iter().map(|value| get(&values, *value)).collect();
                        set1(&mut values, op.eval(&operands, imm));
                    }
                    InstData::Kernel { kernel, args } => {
                        let operands: Vec<u128> = body.list(args).iter().map(|value| get(&values, *value)).collect();
                        for (result, value) in results.iter().zip(kernel.eval(&operands)) {
                            values[*result] = value;
                        }
                    }
                    InstData::Invoke {
                        callee,
                        args,
                        normal,
                        cleanup,
                    } => {
                        let list: Vec<u128> = body.list(args).iter().map(|value| get(&values, *value)).collect();
                        match self.call_callee(callee, &list) {
                            Ok(returned) => {
                                for (value, r) in results.iter().zip(returned) {
                                    values[*value] = r;
                                }
                                flow = Some(self.take_edge(body, &values, normal));
                            }
                            Err(Trap::Unwind { exception }) => {
                                let Flow::Next(block, mut args) = self.take_edge(body, &values, cleanup) else {
                                    unreachable!("edges lead to blocks");
                                };
                                args.insert(0, u128::from(exception));
                                flow = Some(Flow::Next(block, args));
                            }
                            Err(other) => return Err(other),
                        }
                    }
                }
            }
            match flow.expect("verified block ends in a terminator") {
                Flow::Next(next, args) => {
                    block = next;
                    incoming = args;
                }
                Flow::Return(results) => return Ok(Flow::Return(results)),
                Flow::TailCall(callee, args) => return Ok(Flow::TailCall(callee, args)),
            }
        }
    }

    fn data_addr_checked(&self, data: nanorust_ir::DataId) -> Result<u64, Trap> {
        let object = self.module.data(data);
        if object.init.is_none() {
            return Err(Trap::ImportData { name: object.name.clone() });
        }
        Ok(self.data_addrs[data])
    }

    fn take_edge(&self, body: &nanorust_ir::Body, values: &IndexSlice<Value, u128>, call: nanorust_ir::BlockCall) -> Flow {
        let data = body.block_call(call);
        let args = body.list(data.args).iter().map(|value| values[*value]).collect();
        Flow::Next(data.block, args)
    }

    fn call_callee(&mut self, callee: Callee, args: &[u128]) -> Result<Vec<u128>, Trap> {
        match callee {
            Callee::Direct(func) => self.call(func, args),
            Callee::Indirect(_) => {
                let addr = args[0] as u64;
                let Some(func) = self.addr_funcs.get(&addr).copied() else {
                    return Err(Trap::NotAFunction { addr });
                };
                self.call(func, &args[1..])
            }
        }
    }
}
