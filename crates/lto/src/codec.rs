use crate::thin::{RetInfo, ThinSummary};
use nanorust_backend::{ObjectRelocKind, Precompiled, PrecompiledReloc, PrecompiledSymbol};
use nanorust_fncache::Key;
use nanorust_ir::{
    AbiParam, ArmOp, AtomicOrdering, BinaryOp, Block, BlockCall, BlockCallData, BlockData, Body, CallConv, Callee, CastOp, Data, DataId,
    DataInit, FloatCC, FuncId, Inst, InstData, IntCC, JumpTable, JumpTableData, Kernel, Lanes, Linkage, MemFlags, OverflowOp, ParamKind,
    Reloc, RmwOp, SigId, Signature, StackSlot, StackSlotData, SymbolRef, Type, UnaryOp, Value, ValueData, ValueDef, ValueList, VectorOp,
    VectorReduceOp, VectorShiftOp, Visibility, X86Op,
};

pub struct Writer {
    pub bytes: Vec<u8>,
}

impl Writer {
    pub fn with_capacity(capacity: usize) -> Writer {
        Writer {
            bytes: Vec::with_capacity(capacity),
        }
    }

    #[inline(always)]
    pub fn u8(&mut self, value: u8) {
        self.bytes.push(value);
    }

    #[inline(always)]
    pub fn u32(&mut self, value: u32) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    #[inline(always)]
    pub fn u64(&mut self, value: u64) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    #[inline(always)]
    pub fn uv(&mut self, value: u64) {
        if value < 0x80 {
            self.bytes.push(value as u8);
            return;
        }
        if value < 0x4000 {
            self.bytes.extend_from_slice(&[(value as u8) | 0x80, (value >> 7) as u8]);
            return;
        }
        if value < 0x20_0000 {
            self.bytes
                .extend_from_slice(&[(value as u8) | 0x80, ((value >> 7) as u8) | 0x80, (value >> 14) as u8]);
            return;
        }
        self.uv_slow(value);
    }

    #[cold]
    #[inline(never)]
    fn uv_slow(&mut self, mut value: u64) {
        loop {
            let byte = (value & 0x7f) as u8;
            value >>= 7;
            if value == 0 {
                self.bytes.push(byte);
                return;
            }
            self.bytes.push(byte | 0x80);
        }
    }

    #[inline(always)]
    pub fn uv32(&mut self, value: u32) {
        self.uv(u64::from(value));
    }

    #[inline(always)]
    pub fn iv(&mut self, value: i64) {
        self.uv(((value << 1) ^ (value >> 63)) as u64);
    }

    #[inline(always)]
    pub fn u128(&mut self, value: u128) {
        self.uv(value as u64);
        self.uv((value >> 64) as u64);
    }

    pub fn bytes(&mut self, data: &[u8]) {
        self.uv(data.len() as u64);
        self.bytes.extend_from_slice(data);
    }

    pub fn bitset_bools(&mut self, flags: &[bool]) {
        self.uv(flags.len() as u64);
        let packed_len = flags.len().div_ceil(8);
        self.bytes.reserve(packed_len);
        for chunk in flags.chunks(8) {
            let mut byte = 0u8;
            for (bit, &flag) in chunk.iter().enumerate() {
                if flag {
                    byte |= 1u8 << bit;
                }
            }
            self.bytes.push(byte);
        }
    }

    pub fn key(&mut self, key: Key) {
        self.bytes.extend_from_slice(&key.to_bytes());
    }

    #[inline(always)]
    pub fn symbol(&mut self, target: SymbolRef) {
        match target {
            SymbolRef::Func(func) => {
                self.u8(0);
                self.uv32(func.0);
            }
            SymbolRef::Data(data) => {
                self.u8(1);
                self.uv32(data.0);
            }
        }
    }

    #[inline(always)]
    pub fn symbol_with_flag(&mut self, target: SymbolRef, flag: bool) {
        let bit = u8::from(flag) << 1;
        match target {
            SymbolRef::Func(func) => {
                self.u8(bit);
                self.uv32(func.0);
            }
            SymbolRef::Data(data) => {
                self.u8(1 | bit);
                self.uv32(data.0);
            }
        }
    }

    pub fn index_of<T: PartialEq>(&mut self, slice: &[T], value: &T) {
        let index = slice.iter().position(|candidate| candidate == value).expect("enum value in ALL");
        self.u8(index as u8);
    }

    pub fn signature(&mut self, sig: &Signature) {
        self.u8(sig.call_conv as u8);
        self.uv32(sig.params.len() as u32);
        for param in &sig.params {
            self.abi_param(param);
        }
        self.uv32(sig.returns.len() as u32);
        for ret in &sig.returns {
            self.abi_param(ret);
        }
        match sig.variadic {
            None => self.u8(0),
            Some(fixed) => {
                self.u8(1);
                self.uv32(fixed);
            }
        }
    }

    fn abi_param(&mut self, param: &AbiParam) {
        self.u8(param.ty as u8);
        match param.kind {
            ParamKind::Plain => self.u8(0),
            ParamKind::Zext => self.u8(1),
            ParamKind::Sext => self.u8(2),
            ParamKind::Sret => self.u8(3),
            ParamKind::NoAlias { bytes } => {
                self.u8(4);
                self.uv32(bytes);
            }
            ParamKind::Vector => self.u8(5),
            ParamKind::ByVal { size, align } => {
                self.u8(6);
                self.uv32(size);
                self.uv32(align);
            }
        }
    }

    pub fn data(&mut self, data: &Data) {
        self.bytes(data.name.as_bytes());
        self.u8(data.linkage as u8);
        self.u8(data.visibility as u8);
        self.uv32(data.align);
        self.u8((u8::from(data.mutable)) | (u8::from(data.tls) << 1));
        match &data.section {
            None => self.u8(0),
            Some(section) => {
                self.u8(1);
                self.bytes(section.as_bytes());
            }
        }
        match &data.init {
            None => self.u8(0),
            Some(DataInit::Zeros(size)) => {
                self.u8(1);
                self.uv(*size);
            }
            Some(DataInit::Alias(target)) => {
                self.u8(3);
                self.uv32(target.0);
            }
            Some(DataInit::Bytes { bytes, relocs }) => {
                self.u8(2);
                self.bytes(bytes);
                self.uv32(relocs.len() as u32);
                for reloc in relocs {
                    self.uv32(reloc.offset);
                    self.symbol(reloc.target);
                    self.iv(reloc.addend);
                }
            }
        }
    }

    pub fn precompiled(&mut self, helper: &Precompiled) {
        self.bytes(&helper.code);
        self.index_of(Linkage::ALL, &helper.linkage);
        self.index_of(Visibility::ALL, &helper.visibility);
        self.uv32(helper.relocs.len() as u32);
        for reloc in &helper.relocs {
            self.uv(reloc.offset);
            self.bytes(reloc.symbol.as_bytes());
            self.iv(reloc.addend);
            self.index_of(&ObjectRelocKind::ALL, &reloc.kind);
        }
        self.uv32(helper.symbols.len() as u32);
        for sym in &helper.symbols {
            self.bytes(sym.name.as_bytes());
            self.uv(sym.offset);
            self.uv(sym.size);
            self.index_of(Linkage::ALL, &sym.linkage);
            self.index_of(Visibility::ALL, &sym.visibility);
        }
    }

    pub fn thin_summary(&mut self, summary: &ThinSummary) {
        self.uv32(summary.func);
        self.uv32(summary.cost);
        self.u8(summary.flags);
        self.u8(summary.attrs);
        self.uv(summary.nocapture_mask);
        self.uv(summary.const_param_mask);
        self.uv(summary.unused_param_mask);
        match summary.ret_info {
            RetInfo::None => self.u8(0),
            RetInfo::ConstInt(ty, imm) => {
                self.u8(1);
                self.u8(ty as u8);
                self.u128(imm);
            }
            RetInfo::ConstFunc(func) => {
                self.u8(2);
                self.uv32(func.0);
            }
            RetInfo::ConstData(data, offset) => {
                self.u8(3);
                self.uv32(data.0);
                self.iv(i64::from(offset));
            }
            RetInfo::Param(idx) => {
                self.u8(4);
                self.u8(idx);
            }
        }
        self.uv32(summary.body_start);
        self.uv32(summary.body_end);
    }

    fn values(&mut self, values: &[Value]) {
        self.uv(values.len() as u64);
        for value in values {
            self.uv32(value.0);
        }
    }

    fn list(&mut self, list: ValueList) {
        self.uv32(list.start);
        self.uv32(list.len);
    }

    fn callee_remapped(&mut self, callee: Callee, sig_remap: Option<&[u32]>) {
        match callee {
            Callee::Direct(func) => {
                self.u8(0);
                self.uv32(func.0);
            }
            Callee::Indirect(sig) => {
                self.u8(1);
                let id = match sig_remap {
                    Some(remap) => remap[sig.index()],
                    None => sig.0,
                };
                self.uv32(id);
            }
        }
    }

    #[inline(always)]
    fn mem_flags(&mut self, flags: MemFlags) {
        self.u8((flags.align_log2 & 0x7f) | (u8::from(flags.volatile) << 7));
    }

    fn inst(&mut self, inst: &InstData, sig_remap: Option<&[u32]>) {
        match *inst {
            InstData::Iconst { ty, imm } => {
                self.u8(0);
                self.uv(ty as u64);
                self.u128(imm);
            }
            InstData::Fconst { ty, bits } => {
                self.u8(1);
                self.uv(ty as u64);
                self.uv(bits);
            }
            InstData::Unary { op, arg } => {
                self.u8(2);
                self.uv(op as u64);
                self.uv32(arg.0);
            }
            InstData::Binary { op, args } => {
                self.u8(3);
                self.uv(op as u64);
                self.uv32(args[0].0);
                self.uv32(args[1].0);
            }
            InstData::Overflow { op, args } => {
                self.u8(4);
                self.uv(op as u64);
                self.uv32(args[0].0);
                self.uv32(args[1].0);
            }
            InstData::Icmp { cond, args } => {
                self.u8(5);
                self.uv(cond as u64);
                self.uv32(args[0].0);
                self.uv32(args[1].0);
            }
            InstData::Fcmp { cond, args } => {
                self.u8(6);
                self.uv(cond as u64);
                self.uv32(args[0].0);
                self.uv32(args[1].0);
            }
            InstData::Select { args } => {
                self.u8(7);
                self.uv32(args[0].0);
                self.uv32(args[1].0);
                self.uv32(args[2].0);
            }
            InstData::Cast { op, to, arg } => {
                self.u8(8);
                self.uv(op as u64);
                self.uv(to as u64);
                self.uv32(arg.0);
            }
            InstData::Load { ty, flags, offset, addr } => {
                self.u8(9);
                self.uv(ty as u64);
                self.mem_flags(flags);
                self.iv(i64::from(offset));
                self.uv32(addr.0);
            }
            InstData::Store { flags, offset, args } => {
                self.u8(10);
                self.mem_flags(flags);
                self.iv(i64::from(offset));
                self.uv32(args[0].0);
                self.uv32(args[1].0);
            }
            InstData::StackAddr { slot, offset } => {
                self.u8(11);
                self.uv32(slot.0);
                self.iv(i64::from(offset));
            }
            InstData::FuncAddr { func } => {
                self.u8(12);
                self.uv32(func.0);
            }
            InstData::DataAddr { data, offset } => {
                self.u8(13);
                self.uv32(data.0);
                self.iv(i64::from(offset));
            }
            InstData::TlsAddr { data } => {
                self.u8(14);
                self.uv32(data.0);
            }
            InstData::Call { callee, args } => {
                self.u8(15);
                self.callee_remapped(callee, sig_remap);
                self.list(args);
            }
            InstData::Memcpy { args } => {
                self.u8(16);
                self.uv32(args[0].0);
                self.uv32(args[1].0);
                self.uv32(args[2].0);
            }
            InstData::Memmove { args } => {
                self.u8(17);
                self.uv32(args[0].0);
                self.uv32(args[1].0);
                self.uv32(args[2].0);
            }
            InstData::Memset { args } => {
                self.u8(18);
                self.uv32(args[0].0);
                self.uv32(args[1].0);
                self.uv32(args[2].0);
            }
            InstData::AtomicLoad { ty, order, addr } => {
                self.u8(19);
                self.uv(ty as u64);
                self.uv(order as u64);
                self.uv32(addr.0);
            }
            InstData::AtomicStore { order, args } => {
                self.u8(20);
                self.uv(order as u64);
                self.uv32(args[0].0);
                self.uv32(args[1].0);
            }
            InstData::AtomicRmw { ty, op, order, args } => {
                self.u8(21);
                self.uv(ty as u64);
                self.uv(op as u64);
                self.uv(order as u64);
                self.uv32(args[0].0);
                self.uv32(args[1].0);
            }
            InstData::AtomicCas {
                ty,
                success,
                failure,
                args,
            } => {
                self.u8(22);
                self.uv(ty as u64);
                self.uv(success as u64);
                self.uv(failure as u64);
                self.uv32(args[0].0);
                self.uv32(args[1].0);
                self.uv32(args[2].0);
            }
            InstData::Fence { order } => {
                self.u8(23);
                self.uv(order as u64);
            }
            InstData::Jump { dest } => {
                self.u8(24);
                self.uv32(dest.0);
            }
            InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } => {
                self.u8(25);
                self.uv32(cond.0);
                self.uv32(then_dest.0);
                self.uv32(else_dest.0);
            }
            InstData::Switch { arg, table } => {
                self.u8(26);
                self.uv32(arg.0);
                self.uv32(table.0);
            }
            InstData::Return { args } => {
                self.u8(27);
                self.list(args);
            }
            InstData::Unreachable => self.u8(28),
            InstData::Trap => self.u8(29),
            InstData::Invoke {
                callee,
                args,
                normal,
                cleanup,
            } => {
                self.u8(30);
                self.callee_remapped(callee, sig_remap);
                self.list(args);
                self.uv32(normal.0);
                self.uv32(cleanup.0);
            }
            InstData::Vector { op, lanes, args } => {
                self.u8(31);
                self.uv(op as u64);
                self.uv(lanes as u64);
                self.uv32(args[0].0);
                self.uv32(args[1].0);
            }
            InstData::VectorShift { op, lanes, args } => {
                self.u8(32);
                self.uv(op as u64);
                self.uv(lanes as u64);
                self.uv32(args[0].0);
                self.uv32(args[1].0);
            }
            InstData::Splat { lanes, arg } => {
                self.u8(33);
                self.uv(lanes as u64);
                self.uv32(arg.0);
            }
            InstData::ExtractLane { lanes, lane, arg } => {
                self.u8(34);
                self.uv(lanes as u64);
                self.u8(lane);
                self.uv32(arg.0);
            }
            InstData::InsertLane { lanes, lane, args } => {
                self.u8(35);
                self.uv(lanes as u64);
                self.u8(lane);
                self.uv32(args[0].0);
                self.uv32(args[1].0);
            }
            InstData::Shuffle { args, mask } => {
                self.u8(36);
                self.uv32(args[0].0);
                self.uv32(args[1].0);
                self.uv32(mask);
            }
            InstData::Movemask { lanes, arg } => {
                self.u8(37);
                self.uv(lanes as u64);
                self.uv32(arg.0);
            }
            InstData::X86 { op, imm, args } => {
                self.u8(38);
                self.uv(op as u64);
                self.u8(imm);
                self.list(args);
            }
            InstData::Arm { op, args } => {
                self.u8(39);
                self.uv(op as u64);
                self.list(args);
            }
            InstData::TailCall { callee, args } => {
                self.u8(40);
                self.callee_remapped(callee, sig_remap);
                self.list(args);
            }
            InstData::Kernel { kernel, args } => {
                self.u8(41);
                self.uv(kernel as u64);
                self.list(args);
            }
            InstData::VectorReduce { op, lanes, arg } => {
                self.u8(42);
                self.uv(op as u64);
                self.uv(lanes as u64);
                self.uv32(arg.0);
            }
        }
    }

    pub fn body_with_sig_remap(&mut self, body: &Body, sig_remap: Option<&[u32]>) {
        self.uv(body.values.len() as u64);
        for value in &body.values {
            self.uv(value.ty as u64);
            match value.def {
                ValueDef::Param(block, index) => {
                    self.u8(0);
                    self.uv32(block.0);
                    self.uv32(index);
                }
                ValueDef::Result(inst, index) => {
                    self.u8(1);
                    self.uv32(inst.0);
                    self.uv32(index);
                }
                ValueDef::Alias(target) => {
                    self.u8(2);
                    self.uv32(target.0);
                }
                ValueDef::Unused => self.u8(3),
            }
        }
        self.uv(body.insts.len() as u64);
        for inst in &body.insts {
            self.inst(inst, sig_remap);
        }
        self.uv(body.results.len() as u64);
        for list in &body.results {
            self.list(*list);
        }
        self.uv(body.blocks.len() as u64);
        for block in &body.blocks {
            self.values(&block.params);
            self.uv(block.insts.len() as u64);
            for inst in &block.insts {
                self.uv32(inst.0);
            }
            self.u8((u8::from(block.cold)) | (u8::from(block.catch) << 1));
        }
        self.uv(body.layout.len() as u64);
        for block in &body.layout {
            self.uv32(block.0);
        }
        self.values(&body.pool);
        self.uv(body.block_calls.len() as u64);
        for call in &body.block_calls {
            self.uv32(call.block.0);
            self.list(call.args);
        }
        self.uv(body.jump_tables.len() as u64);
        for table in &body.jump_tables {
            self.uv(table.cases.len() as u64);
            for (value, call) in &table.cases {
                self.u128(*value);
                self.uv32(call.0);
            }
            self.uv32(table.default.0);
        }
        self.uv(body.slots.len() as u64);
        for slot in &body.slots {
            self.uv32(slot.size);
            self.uv32(slot.align);
        }
        self.uv(body.shuffles.len() as u64);
        for mask in &body.shuffles {
            self.bytes.extend_from_slice(mask);
        }
    }
}

pub struct Reader<'a> {
    pub bytes: &'a [u8],
    pub pos: usize,
}

impl<'a> Reader<'a> {
    pub fn slice(&mut self, len: usize) -> Result<&'a [u8], String> {
        let end = self.pos.checked_add(len).ok_or_else(|| "LTO image truncated".to_string())?;
        let slice = self.bytes.get(self.pos..end).ok_or_else(|| "LTO image truncated".to_string())?;
        self.pos = end;
        Ok(slice)
    }

    #[inline(always)]
    pub fn u8(&mut self) -> Result<u8, String> {
        let Some(&byte) = self.bytes.get(self.pos) else {
            return Err("LTO image truncated".to_string());
        };
        self.pos += 1;
        Ok(byte)
    }

    #[inline(always)]
    pub fn u32(&mut self) -> Result<u32, String> {
        let slice = self.slice(4)?;
        Ok(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
    }

    #[inline(always)]
    pub fn u64(&mut self) -> Result<u64, String> {
        let slice = self.slice(8)?;
        Ok(u64::from_le_bytes([
            slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
        ]))
    }

    #[inline(always)]
    pub fn uv(&mut self) -> Result<u64, String> {
        let first = self.u8()?;
        if first < 0x80 { Ok(u64::from(first)) } else { self.uv_slow(first) }
    }

    #[cold]
    #[inline(never)]
    fn uv_slow(&mut self, first: u8) -> Result<u64, String> {
        let mut value = u64::from(first & 0x7f);
        let mut shift = 7u32;
        loop {
            let byte = self.u8()?;
            if shift >= 64 || (shift == 63 && byte > 1) {
                return Err("LTO image varint overflow".to_string());
            }
            value |= u64::from(byte & 0x7f) << shift;
            if byte & 0x80 == 0 {
                return Ok(value);
            }
            shift += 7;
        }
    }

    #[inline(always)]
    pub fn uv32(&mut self) -> Result<u32, String> {
        u32::try_from(self.uv()?).map_err(|_| "LTO image value exceeds u32".to_string())
    }

    #[inline(always)]
    pub fn iv(&mut self) -> Result<i64, String> {
        let value = self.uv()?;
        Ok(((value >> 1) as i64) ^ -((value & 1) as i64))
    }

    #[inline(always)]
    fn i32(&mut self) -> Result<i32, String> {
        i32::try_from(self.iv()?).map_err(|_| "LTO image value exceeds i32".to_string())
    }

    #[inline(always)]
    pub fn u128(&mut self) -> Result<u128, String> {
        let low = self.uv()?;
        let high = self.uv()?;
        Ok(u128::from(low) | (u128::from(high) << 64))
    }

    fn bounded_len(&mut self) -> Result<usize, String> {
        let len = self.uv()?;
        if len > (self.bytes.len() - self.pos) as u64 {
            return Err("LTO image length exceeds input".to_string());
        }
        Ok(len as usize)
    }

    pub fn bytes(&mut self) -> Result<&'a [u8], String> {
        let len = self.bounded_len()?;
        self.slice(len)
    }

    pub fn string(&mut self) -> Result<String, String> {
        let bytes = self.bytes()?;
        std::str::from_utf8(bytes)
            .map(str::to_owned)
            .map_err(|_| "LTO image invalid UTF-8".to_string())
    }

    pub fn bitset_bools(&mut self) -> Result<Vec<bool>, String> {
        let len = self.uv()? as usize;
        let packed_len = len.div_ceil(8);
        let packed = self.slice(packed_len)?;
        let mut out = Vec::with_capacity(len);
        for index in 0..len {
            let byte = packed[index >> 3];
            out.push((byte & (1u8 << (index & 7))) != 0);
        }
        Ok(out)
    }

    pub fn key(&mut self) -> Result<Key, String> {
        let slice = self.slice(16)?;
        let mut bytes = [0u8; 16];
        bytes.copy_from_slice(slice);
        Ok(Key::from_bytes(bytes))
    }

    #[inline(always)]
    pub fn symbol(&mut self) -> Result<SymbolRef, String> {
        match self.u8()? {
            0 => Ok(SymbolRef::Func(FuncId(self.uv32()?))),
            1 => Ok(SymbolRef::Data(DataId(self.uv32()?))),
            other => Err(format!("LTO image bad symbol tag {other}")),
        }
    }

    #[inline(always)]
    pub fn symbol_with_flag(&mut self) -> Result<(SymbolRef, bool), String> {
        let tag = self.u8()?;
        let flag = (tag & 2) != 0;
        match tag & !2 {
            0 => Ok((SymbolRef::Func(FuncId(self.uv32()?)), flag)),
            1 => Ok((SymbolRef::Data(DataId(self.uv32()?)), flag)),
            other => Err(format!("LTO image bad symbol tag {other}")),
        }
    }

    pub fn read_index<T: Copy>(&mut self, slice: &[T], what: &str) -> Result<T, String> {
        let index = self.u8()? as usize;
        slice.get(index).copied().ok_or_else(|| format!("LTO image bad {what} {index}"))
    }

    fn named<T: Copy>(&mut self, slice: &[T], what: &str) -> Result<T, String> {
        let index = self.uv()? as usize;
        slice.get(index).copied().ok_or_else(|| format!("LTO image bad {what} {index}"))
    }

    pub fn signature(&mut self) -> Result<Signature, String> {
        let call_conv = self.read_index(CallConv::ALL, "calling convention")?;
        let param_count = self.uv32()? as usize;
        let mut params = Vec::with_capacity(param_count);
        for _ in 0..param_count {
            params.push(self.abi_param()?);
        }
        let ret_count = self.uv32()? as usize;
        let mut returns = Vec::with_capacity(ret_count);
        for _ in 0..ret_count {
            returns.push(self.abi_param()?);
        }
        let variadic = match self.u8()? {
            0 => None,
            1 => Some(self.uv32()?),
            other => return Err(format!("LTO image bad variadic tag {other}")),
        };
        Ok(Signature {
            call_conv,
            params,
            returns,
            variadic,
        })
    }

    fn abi_param(&mut self) -> Result<AbiParam, String> {
        let ty = self.read_index(Type::ALL, "type")?;
        let kind = match self.u8()? {
            0 => ParamKind::Plain,
            1 => ParamKind::Zext,
            2 => ParamKind::Sext,
            3 => ParamKind::Sret,
            4 => ParamKind::NoAlias { bytes: self.uv32()? },
            5 => ParamKind::Vector,
            6 => ParamKind::ByVal {
                size: self.uv32()?,
                align: self.uv32()?,
            },
            other => return Err(format!("LTO image bad param kind {other}")),
        };
        Ok(AbiParam { ty, kind })
    }

    pub fn data(&mut self) -> Result<Data, String> {
        let name = self.string()?;
        let linkage = self.read_index(Linkage::ALL, "data linkage")?;
        let visibility = self.read_index(Visibility::ALL, "data visibility")?;
        let align = self.uv32()?;
        let flags = self.u8()?;
        let mutable = (flags & 1) != 0;
        let tls = (flags & 2) != 0;
        let section = match self.u8()? {
            0 => None,
            1 => Some(self.string()?),
            other => return Err(format!("LTO image bad section tag {other}")),
        };
        let init = match self.u8()? {
            0 => None,
            1 => Some(DataInit::Zeros(self.uv()?)),
            3 => Some(DataInit::Alias(DataId(self.uv32()?))),
            2 => {
                let bytes = self.bytes()?.to_vec();
                let count = self.uv32()? as usize;
                let mut relocs = Vec::with_capacity(count);
                for _ in 0..count {
                    relocs.push(Reloc {
                        offset: self.uv32()?,
                        target: self.symbol()?,
                        addend: self.iv()?,
                    });
                }
                Some(DataInit::Bytes { bytes, relocs })
            }
            other => return Err(format!("LTO image bad data init tag {other}")),
        };
        Ok(Data {
            name,
            linkage,
            visibility,
            align,
            mutable,
            tls,
            section,
            init,
        })
    }

    pub fn precompiled(&mut self) -> Result<Precompiled, String> {
        let code = self.bytes()?.to_vec();
        let linkage = self.read_index(Linkage::ALL, "helper linkage")?;
        let visibility = self.read_index(Visibility::ALL, "helper visibility")?;
        let count = self.uv32()? as usize;
        let mut relocs = Vec::with_capacity(count);
        for _ in 0..count {
            relocs.push(PrecompiledReloc {
                offset: self.uv()?,
                symbol: self.string()?,
                addend: self.iv()?,
                kind: self.read_index(&ObjectRelocKind::ALL, "helper reloc kind")?,
            });
        }
        let sym_count = self.uv32()? as usize;
        let mut symbols = Vec::with_capacity(sym_count);
        for _ in 0..sym_count {
            symbols.push(PrecompiledSymbol {
                name: self.string()?,
                offset: self.uv()?,
                size: self.uv()?,
                linkage: self.read_index(Linkage::ALL, "helper symbol linkage")?,
                visibility: self.read_index(Visibility::ALL, "helper symbol visibility")?,
            });
        }
        Ok(Precompiled {
            code,
            relocs,
            linkage,
            visibility,
            symbols,
        })
    }

    pub fn thin_summary(&mut self) -> Result<ThinSummary, String> {
        let func = self.uv32()?;
        let cost = self.uv32()?;
        let flags = self.u8()?;
        let attrs = self.u8()?;
        let nocapture_mask = self.uv()?;
        let const_param_mask = self.uv()?;
        let unused_param_mask = self.uv()?;
        let ret_info = match self.u8()? {
            0 => RetInfo::None,
            1 => RetInfo::ConstInt(self.read_index(Type::ALL, "type")?, self.u128()?),
            2 => RetInfo::ConstFunc(FuncId(self.uv32()?)),
            3 => RetInfo::ConstData(DataId(self.uv32()?), self.i32()?),
            4 => RetInfo::Param(self.u8()?),
            other => return Err(format!("LTO image bad ret_info tag {other}")),
        };
        let body_start = self.uv32()?;
        let body_end = self.uv32()?;
        Ok(ThinSummary {
            func,
            cost,
            flags,
            attrs,
            nocapture_mask,
            const_param_mask,
            unused_param_mask,
            ret_info,
            body_start,
            body_end,
        })
    }

    #[inline(always)]
    fn value(&mut self) -> Result<Value, String> {
        Ok(Value(self.uv32()?))
    }

    fn values(&mut self) -> Result<Vec<Value>, String> {
        let len = self.bounded_len()?;
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            out.push(self.value()?);
        }
        Ok(out)
    }

    fn list(&mut self) -> Result<ValueList, String> {
        Ok(ValueList {
            start: self.uv32()?,
            len: self.uv32()?,
        })
    }

    fn callee(&mut self) -> Result<Callee, String> {
        match self.u8()? {
            0 => Ok(Callee::Direct(FuncId(self.uv32()?))),
            1 => Ok(Callee::Indirect(SigId(self.uv32()?))),
            other => Err(format!("LTO image bad callee tag {other}")),
        }
    }

    #[inline(always)]
    fn mem_flags(&mut self) -> Result<MemFlags, String> {
        let byte = self.u8()?;
        Ok(MemFlags {
            align_log2: byte & 0x7f,
            volatile: (byte & 0x80) != 0,
        })
    }

    fn inst(&mut self) -> Result<InstData, String> {
        Ok(match self.u8()? {
            0 => InstData::Iconst {
                ty: self.named(Type::ALL, "type")?,
                imm: self.u128()?,
            },
            1 => InstData::Fconst {
                ty: self.named(Type::ALL, "type")?,
                bits: self.uv()?,
            },
            2 => InstData::Unary {
                op: self.named(UnaryOp::ALL, "unary op")?,
                arg: self.value()?,
            },
            3 => InstData::Binary {
                op: self.named(BinaryOp::ALL, "binary op")?,
                args: [self.value()?, self.value()?],
            },
            4 => InstData::Overflow {
                op: self.named(OverflowOp::ALL, "overflow op")?,
                args: [self.value()?, self.value()?],
            },
            5 => InstData::Icmp {
                cond: self.named(IntCC::ALL, "icmp cond")?,
                args: [self.value()?, self.value()?],
            },
            6 => InstData::Fcmp {
                cond: self.named(FloatCC::ALL, "fcmp cond")?,
                args: [self.value()?, self.value()?],
            },
            7 => InstData::Select {
                args: [self.value()?, self.value()?, self.value()?],
            },
            8 => InstData::Cast {
                op: self.named(CastOp::ALL, "cast op")?,
                to: self.named(Type::ALL, "type")?,
                arg: self.value()?,
            },
            9 => InstData::Load {
                ty: self.named(Type::ALL, "type")?,
                flags: self.mem_flags()?,
                offset: self.i32()?,
                addr: self.value()?,
            },
            10 => InstData::Store {
                flags: self.mem_flags()?,
                offset: self.i32()?,
                args: [self.value()?, self.value()?],
            },
            11 => InstData::StackAddr {
                slot: StackSlot(self.uv32()?),
                offset: self.i32()?,
            },
            12 => InstData::FuncAddr {
                func: FuncId(self.uv32()?),
            },
            13 => InstData::DataAddr {
                data: DataId(self.uv32()?),
                offset: self.i32()?,
            },
            14 => InstData::TlsAddr {
                data: DataId(self.uv32()?),
            },
            15 => InstData::Call {
                callee: self.callee()?,
                args: self.list()?,
            },
            16 => InstData::Memcpy {
                args: [self.value()?, self.value()?, self.value()?],
            },
            17 => InstData::Memmove {
                args: [self.value()?, self.value()?, self.value()?],
            },
            18 => InstData::Memset {
                args: [self.value()?, self.value()?, self.value()?],
            },
            19 => InstData::AtomicLoad {
                ty: self.named(Type::ALL, "type")?,
                order: self.named(AtomicOrdering::ALL, "ordering")?,
                addr: self.value()?,
            },
            20 => InstData::AtomicStore {
                order: self.named(AtomicOrdering::ALL, "ordering")?,
                args: [self.value()?, self.value()?],
            },
            21 => InstData::AtomicRmw {
                ty: self.named(Type::ALL, "type")?,
                op: self.named(RmwOp::ALL, "rmw op")?,
                order: self.named(AtomicOrdering::ALL, "ordering")?,
                args: [self.value()?, self.value()?],
            },
            22 => InstData::AtomicCas {
                ty: self.named(Type::ALL, "type")?,
                success: self.named(AtomicOrdering::ALL, "ordering")?,
                failure: self.named(AtomicOrdering::ALL, "ordering")?,
                args: [self.value()?, self.value()?, self.value()?],
            },
            23 => InstData::Fence {
                order: self.named(AtomicOrdering::ALL, "ordering")?,
            },
            24 => InstData::Jump {
                dest: BlockCall(self.uv32()?),
            },
            25 => InstData::Brif {
                cond: self.value()?,
                then_dest: BlockCall(self.uv32()?),
                else_dest: BlockCall(self.uv32()?),
            },
            26 => InstData::Switch {
                arg: self.value()?,
                table: JumpTable(self.uv32()?),
            },
            27 => InstData::Return { args: self.list()? },
            28 => InstData::Unreachable,
            29 => InstData::Trap,
            30 => InstData::Invoke {
                callee: self.callee()?,
                args: self.list()?,
                normal: BlockCall(self.uv32()?),
                cleanup: BlockCall(self.uv32()?),
            },
            31 => InstData::Vector {
                op: self.named(VectorOp::ALL, "vector op")?,
                lanes: self.named(Lanes::ALL, "lanes")?,
                args: [self.value()?, self.value()?],
            },
            32 => InstData::VectorShift {
                op: self.named(VectorShiftOp::ALL, "vector shift")?,
                lanes: self.named(Lanes::ALL, "lanes")?,
                args: [self.value()?, self.value()?],
            },
            33 => InstData::Splat {
                lanes: self.named(Lanes::ALL, "lanes")?,
                arg: self.value()?,
            },
            34 => InstData::ExtractLane {
                lanes: self.named(Lanes::ALL, "lanes")?,
                lane: self.u8()?,
                arg: self.value()?,
            },
            35 => InstData::InsertLane {
                lanes: self.named(Lanes::ALL, "lanes")?,
                lane: self.u8()?,
                args: [self.value()?, self.value()?],
            },
            36 => InstData::Shuffle {
                args: [self.value()?, self.value()?],
                mask: self.uv32()?,
            },
            37 => InstData::Movemask {
                lanes: self.named(Lanes::ALL, "lanes")?,
                arg: self.value()?,
            },
            38 => InstData::X86 {
                op: self.named(X86Op::ALL, "x86 op")?,
                imm: self.u8()?,
                args: self.list()?,
            },
            39 => InstData::Arm {
                op: self.named(ArmOp::ALL, "arm op")?,
                args: self.list()?,
            },
            40 => InstData::TailCall {
                callee: self.callee()?,
                args: self.list()?,
            },
            41 => InstData::Kernel {
                kernel: self.named(Kernel::ALL, "kernel")?,
                args: self.list()?,
            },
            42 => InstData::VectorReduce {
                op: self.named(VectorReduceOp::ALL, "vector reduce op")?,
                lanes: self.named(Lanes::ALL, "lanes")?,
                arg: self.value()?,
            },
            other => return Err(format!("LTO image bad inst tag {other}")),
        })
    }

    pub fn body(&mut self) -> Result<Body, String> {
        let mut body = Body::default();
        let count = self.bounded_len()?;
        body.values.reserve(count);
        for _ in 0..count {
            let ty = self.named(Type::ALL, "type")?;
            let def = match self.u8()? {
                0 => ValueDef::Param(Block(self.uv32()?), self.uv32()?),
                1 => ValueDef::Result(Inst(self.uv32()?), self.uv32()?),
                2 => ValueDef::Alias(self.value()?),
                3 => ValueDef::Unused,
                other => return Err(format!("LTO image bad value def {other}")),
            };
            body.values.push(ValueData { ty, def });
        }
        let count = self.bounded_len()?;
        body.insts.reserve(count);
        for _ in 0..count {
            body.insts.push(self.inst()?);
        }
        let count = self.bounded_len()?;
        body.results.reserve(count);
        for _ in 0..count {
            body.results.push(self.list()?);
        }
        let count = self.bounded_len()?;
        body.blocks.reserve(count);
        for _ in 0..count {
            let params = self.values()?;
            let inst_count = self.bounded_len()?;
            let mut insts = Vec::with_capacity(inst_count);
            for _ in 0..inst_count {
                insts.push(Inst(self.uv32()?));
            }
            let flags = self.u8()?;
            body.blocks.push(BlockData {
                params,
                insts,
                cold: (flags & 1) != 0,
                catch: (flags & 2) != 0,
            });
        }
        let count = self.bounded_len()?;
        body.layout.reserve(count);
        for _ in 0..count {
            body.layout.push(Block(self.uv32()?));
        }
        body.pool = self.values()?;
        let count = self.bounded_len()?;
        body.block_calls.reserve(count);
        for _ in 0..count {
            body.block_calls.push(BlockCallData {
                block: Block(self.uv32()?),
                args: self.list()?,
            });
        }
        let count = self.bounded_len()?;
        body.jump_tables.reserve(count);
        for _ in 0..count {
            let case_count = self.bounded_len()?;
            let mut cases = Vec::with_capacity(case_count);
            for _ in 0..case_count {
                cases.push((self.u128()?, BlockCall(self.uv32()?)));
            }
            body.jump_tables.push(JumpTableData {
                cases,
                default: BlockCall(self.uv32()?),
            });
        }
        let count = self.bounded_len()?;
        body.slots.reserve(count);
        for _ in 0..count {
            body.slots.push(StackSlotData {
                size: self.uv32()?,
                align: self.uv32()?,
            });
        }
        let count = self.bounded_len()?;
        body.shuffles.reserve(count);
        for _ in 0..count {
            let slice = self.slice(16)?;
            let mut mask = [0u8; 16];
            mask.copy_from_slice(slice);
            body.shuffles.push(mask);
        }
        Ok(body)
    }
}
