use crate::read::Record;
use crate::schema::{self, NONE};
use crate::section::S;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Proj {
    Deref,
    Field { field: u32, ty: u32 },
    Index { local: u32 },
    ConstantIndex { offset: u32, min_length: u32, from_end: bool },
    Subslice { from: u32, to: u32, from_end: bool },
    Downcast { variant: u32 },
    OpaqueCast { ty: u32 },
    UnwrapUnsafeBinder { ty: u32 },
    PhantomDeref,
}

#[derive(Clone, Copy)]
pub struct Place<'r, 'a> {
    record: &'r Record<'a>,
    pub local: u32,
    projections: usize,
    count: u32,
}

impl<'r, 'a> Place<'r, 'a> {
    pub fn projection_count(&self) -> u32 {
        self.count
    }

    pub fn projections(&self) -> impl Iterator<Item = Proj> + 'r {
        let mut decoder = Decoder {
            record: self.record,
            at: self.projections,
        };
        (0..self.count).map(move |_| decoder.proj())
    }
}

#[derive(Clone, Copy)]
pub enum Operand<'r, 'a> {
    Copy(Place<'r, 'a>),
    Move(Place<'r, 'a>),
    Const(u32),
    RuntimeChecks(u32),
}

#[derive(Clone, Copy)]
pub struct Operands<'r, 'a> {
    record: &'r Record<'a>,
    at: usize,
    pub count: u32,
}

impl<'r, 'a> Operands<'r, 'a> {
    pub fn iter(&self) -> impl Iterator<Item = Operand<'r, 'a>> + 'r {
        let mut decoder = Decoder {
            record: self.record,
            at: self.at,
        };
        (0..self.count).map(move |_| decoder.operand())
    }
}

#[derive(Clone, Copy)]
pub enum Rvalue<'r, 'a> {
    Use {
        operand: Operand<'r, 'a>,
        retag: bool,
    },
    Repeat {
        operand: Operand<'r, 'a>,
        count: u32,
    },
    Ref {
        region: u32,
        kind: u32,
        place: Place<'r, 'a>,
    },
    ThreadLocalRef {
        def: u32,
    },
    RawPtr {
        kind: u32,
        place: Place<'r, 'a>,
    },
    Cast {
        kind: u32,
        ty: u32,
        operand: Operand<'r, 'a>,
    },
    Binary {
        op: u32,
        left: Operand<'r, 'a>,
        right: Operand<'r, 'a>,
    },
    Unary {
        op: u32,
        operand: Operand<'r, 'a>,
    },
    Discriminant {
        place: Place<'r, 'a>,
    },
    Aggregate {
        kind: u32,
        a: u32,
        b: u32,
        list: u32,
        field: u32,
        operands: Operands<'r, 'a>,
    },
    CopyForDeref {
        place: Place<'r, 'a>,
    },
    WrapUnsafeBinder {
        ty: u32,
        operand: Operand<'r, 'a>,
    },
    Reborrow {
        ty: u32,
        mutable: bool,
        place: Place<'r, 'a>,
    },
}

#[derive(Clone, Copy)]
pub enum Statement<'r, 'a> {
    Assign {
        place: Place<'r, 'a>,
        rvalue: Rvalue<'r, 'a>,
    },
    SetDiscriminant {
        place: Place<'r, 'a>,
        variant: u32,
    },
    StorageLive {
        local: u32,
    },
    StorageDead {
        local: u32,
    },
    Assume {
        operand: Operand<'r, 'a>,
    },
    CopyNonOverlapping {
        src: Operand<'r, 'a>,
        dst: Operand<'r, 'a>,
        count: Operand<'r, 'a>,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unwind {
    pub kind: u32,
    pub block: u32,
}

#[derive(Clone, Copy)]
pub struct SwitchTargets<'r, 'a> {
    record: &'r Record<'a>,
    at: usize,
    pub count: u32,
}

impl<'r, 'a> SwitchTargets<'r, 'a> {
    pub fn iter(&self) -> impl Iterator<Item = (u128, u32)> + 'r {
        let record = self.record;
        let at = self.at;
        (0..self.count as usize).map(move |index| {
            let base = at + index * 5;
            let word = |offset: usize| record.u32(S::MirCode, base + offset) as u128;
            (word(0) | word(1) << 32 | word(2) << 64 | word(3) << 96, word(4) as u32)
        })
    }
}

#[derive(Clone, Copy)]
pub enum AssertMessage<'r, 'a> {
    BoundsCheck {
        len: Operand<'r, 'a>,
        index: Operand<'r, 'a>,
    },
    Overflow {
        op: u32,
        left: Operand<'r, 'a>,
        right: Operand<'r, 'a>,
    },
    OverflowNeg {
        operand: Operand<'r, 'a>,
    },
    DivisionByZero {
        operand: Operand<'r, 'a>,
    },
    RemainderByZero {
        operand: Operand<'r, 'a>,
    },
    Misaligned {
        required: Operand<'r, 'a>,
        found: Operand<'r, 'a>,
    },
    InvalidEnum {
        operand: Operand<'r, 'a>,
    },
    Other {
        kind: u32,
    },
}

#[derive(Clone, Copy)]
pub enum Terminator<'r, 'a> {
    Goto {
        target: u32,
    },
    Switch {
        discr: Operand<'r, 'a>,
        targets: SwitchTargets<'r, 'a>,
        otherwise: u32,
    },
    Resume,
    Terminate {
        abi: bool,
    },
    Return,
    Unreachable,
    Drop {
        place: Place<'r, 'a>,
        target: u32,
        unwind: Unwind,
        replace: bool,
        drop: u32,
        location: u32,
    },
    Call {
        func: Operand<'r, 'a>,
        args: Operands<'r, 'a>,
        destination: Place<'r, 'a>,
        target: u32,
        unwind: Unwind,
        location: u32,
    },
    TailCall {
        func: Operand<'r, 'a>,
        args: Operands<'r, 'a>,
        location: u32,
    },
    Assert {
        cond: Operand<'r, 'a>,
        expected: bool,
        message: AssertMessage<'r, 'a>,
        target: u32,
        unwind: Unwind,
        location: u32,
    },
    Unsupported,
}

#[derive(Clone, Copy)]
pub enum Op<'r, 'a> {
    Statement(Statement<'r, 'a>),
    Terminator(Terminator<'r, 'a>),
}

pub struct Decoder<'r, 'a> {
    record: &'r Record<'a>,
    at: usize,
}

impl<'r, 'a> Decoder<'r, 'a> {
    pub fn new(record: &'r Record<'a>, at: usize) -> Decoder<'r, 'a> {
        Decoder { record, at }
    }

    fn next(&mut self) -> u32 {
        let word = self.record.u32(S::MirCode, self.at);
        self.at += 1;
        word
    }

    fn proj(&mut self) -> Proj {
        match self.next() {
            schema::PROJ_DEREF => Proj::Deref,
            schema::PROJ_FIELD => {
                let field = self.next();
                Proj::Field { field, ty: self.next() }
            }
            schema::PROJ_INDEX => Proj::Index { local: self.next() },
            schema::PROJ_CONSTANT_INDEX => {
                let (offset, min_length, from_end) = (self.next(), self.next(), self.next() == 1);
                Proj::ConstantIndex {
                    offset,
                    min_length,
                    from_end,
                }
            }
            schema::PROJ_SUBSLICE => {
                let (from, to, from_end) = (self.next(), self.next(), self.next() == 1);
                Proj::Subslice { from, to, from_end }
            }
            schema::PROJ_DOWNCAST => Proj::Downcast { variant: self.next() },
            schema::PROJ_OPAQUE_CAST => Proj::OpaqueCast { ty: self.next() },
            schema::PROJ_UNWRAP_BINDER => Proj::UnwrapUnsafeBinder { ty: self.next() },
            _ => Proj::PhantomDeref,
        }
    }

    pub fn place(&mut self) -> Place<'r, 'a> {
        let local = self.next();
        let count = self.next();
        let projections = self.at;
        for _ in 0..count {
            self.proj();
        }
        Place {
            record: self.record,
            local,
            projections,
            count,
        }
    }

    pub fn operand(&mut self) -> Operand<'r, 'a> {
        match self.next() {
            schema::OPERAND_COPY => Operand::Copy(self.place()),
            schema::OPERAND_MOVE => Operand::Move(self.place()),
            schema::OPERAND_CONST => Operand::Const(self.next()),
            _ => Operand::RuntimeChecks(self.next()),
        }
    }

    fn operands(&mut self, count: u32) -> Operands<'r, 'a> {
        let at = self.at;
        for _ in 0..count {
            self.operand();
        }
        Operands {
            record: self.record,
            at,
            count,
        }
    }

    fn unwind(&mut self) -> Unwind {
        let kind = self.next();
        Unwind { kind, block: self.next() }
    }

    pub fn rvalue(&mut self) -> Rvalue<'r, 'a> {
        match self.next() {
            schema::RV_USE => {
                let operand = self.operand();
                Rvalue::Use {
                    operand,
                    retag: self.next() == 1,
                }
            }
            schema::RV_REPEAT => {
                let operand = self.operand();
                Rvalue::Repeat {
                    operand,
                    count: self.next(),
                }
            }
            schema::RV_REF => {
                let (region, kind) = (self.next(), self.next());
                Rvalue::Ref {
                    region,
                    kind,
                    place: self.place(),
                }
            }
            schema::RV_THREAD_LOCAL_REF => Rvalue::ThreadLocalRef { def: self.next() },
            schema::RV_RAW_PTR => {
                let kind = self.next();
                Rvalue::RawPtr { kind, place: self.place() }
            }
            schema::RV_CAST => {
                let (kind, ty) = (self.next(), self.next());
                Rvalue::Cast {
                    kind,
                    ty,
                    operand: self.operand(),
                }
            }
            schema::RV_BINARY => {
                let op = self.next();
                let left = self.operand();
                Rvalue::Binary {
                    op,
                    left,
                    right: self.operand(),
                }
            }
            schema::RV_UNARY => {
                let op = self.next();
                Rvalue::Unary {
                    op,
                    operand: self.operand(),
                }
            }
            schema::RV_DISCRIMINANT => Rvalue::Discriminant { place: self.place() },
            schema::RV_AGGREGATE => {
                let (kind, a, b, list, field, count) = (self.next(), self.next(), self.next(), self.next(), self.next(), self.next());
                Rvalue::Aggregate {
                    kind,
                    a,
                    b,
                    list,
                    field,
                    operands: self.operands(count),
                }
            }
            schema::RV_COPY_FOR_DEREF => Rvalue::CopyForDeref { place: self.place() },
            schema::RV_WRAP_BINDER => {
                let ty = self.next();
                Rvalue::WrapUnsafeBinder {
                    ty,
                    operand: self.operand(),
                }
            }
            _ => {
                let (ty, mutable) = (self.next(), self.next() == 1);
                Rvalue::Reborrow {
                    ty,
                    mutable,
                    place: self.place(),
                }
            }
        }
    }

    pub fn op(&mut self) -> Op<'r, 'a> {
        let statement = match self.next() {
            schema::ST_ASSIGN => {
                let place = self.place();
                Statement::Assign {
                    place,
                    rvalue: self.rvalue(),
                }
            }
            schema::ST_SET_DISCRIMINANT => {
                let place = self.place();
                Statement::SetDiscriminant {
                    place,
                    variant: self.next(),
                }
            }
            schema::ST_STORAGE_LIVE => Statement::StorageLive { local: self.next() },
            schema::ST_STORAGE_DEAD => Statement::StorageDead { local: self.next() },
            schema::ST_ASSUME => Statement::Assume { operand: self.operand() },
            schema::ST_COPY_NONOVERLAPPING => {
                let src = self.operand();
                let dst = self.operand();
                Statement::CopyNonOverlapping {
                    src,
                    dst,
                    count: self.operand(),
                }
            }
            opcode => return Op::Terminator(self.terminator(opcode)),
        };
        Op::Statement(statement)
    }

    fn terminator(&mut self, opcode: u32) -> Terminator<'r, 'a> {
        match opcode {
            schema::TM_GOTO => Terminator::Goto { target: self.next() },
            schema::TM_SWITCH => {
                let discr = self.operand();
                let count = self.next();
                let targets = SwitchTargets {
                    record: self.record,
                    at: self.at,
                    count,
                };
                self.at += count as usize * 5;
                Terminator::Switch {
                    discr,
                    targets,
                    otherwise: self.next(),
                }
            }
            schema::TM_RESUME => Terminator::Resume,
            schema::TM_TERMINATE => Terminator::Terminate { abi: self.next() == 1 },
            schema::TM_RETURN => Terminator::Return,
            schema::TM_UNREACHABLE => Terminator::Unreachable,
            schema::TM_DROP => {
                let place = self.place();
                let target = self.next();
                let unwind = self.unwind();
                let (replace, drop, location) = (self.next() == 1, self.next(), self.next());
                Terminator::Drop {
                    place,
                    target,
                    unwind,
                    replace,
                    drop,
                    location,
                }
            }
            schema::TM_CALL => {
                let func = self.operand();
                let count = self.next();
                let args = self.operands(count);
                let destination = self.place();
                let target = self.next();
                let unwind = self.unwind();
                Terminator::Call {
                    func,
                    args,
                    destination,
                    target,
                    unwind,
                    location: self.next(),
                }
            }
            schema::TM_TAIL_CALL => {
                let func = self.operand();
                let count = self.next();
                let args = self.operands(count);
                Terminator::TailCall {
                    func,
                    args,
                    location: self.next(),
                }
            }
            schema::TM_ASSERT => {
                let cond = self.operand();
                let expected = self.next() == 1;
                let message = match self.next() {
                    schema::ASSERT_BOUNDS_CHECK => {
                        let len = self.operand();
                        AssertMessage::BoundsCheck {
                            len,
                            index: self.operand(),
                        }
                    }
                    schema::ASSERT_OVERFLOW => {
                        let op = self.next();
                        let left = self.operand();
                        AssertMessage::Overflow {
                            op,
                            left,
                            right: self.operand(),
                        }
                    }
                    schema::ASSERT_OVERFLOW_NEG => AssertMessage::OverflowNeg { operand: self.operand() },
                    schema::ASSERT_DIVISION_BY_ZERO => AssertMessage::DivisionByZero { operand: self.operand() },
                    schema::ASSERT_REMAINDER_BY_ZERO => AssertMessage::RemainderByZero { operand: self.operand() },
                    schema::ASSERT_MISALIGNED => {
                        let required = self.operand();
                        AssertMessage::Misaligned {
                            required,
                            found: self.operand(),
                        }
                    }
                    schema::ASSERT_INVALID_ENUM => AssertMessage::InvalidEnum { operand: self.operand() },
                    kind => AssertMessage::Other { kind },
                };
                let target = self.next();
                let unwind = self.unwind();
                Terminator::Assert {
                    cond,
                    expected,
                    message,
                    target,
                    unwind,
                    location: self.next(),
                }
            }
            _ => Terminator::Unsupported,
        }
    }
}

#[derive(Clone, Copy)]
pub struct Body<'r, 'a> {
    record: &'r Record<'a>,
    pub row: usize,
}

impl<'r, 'a> Body<'r, 'a> {
    pub fn new(record: &'r Record<'a>, row: usize) -> Body<'r, 'a> {
        assert!(row < record.rows(S::MirDef));
        Body { record, row }
    }

    pub fn def(&self) -> u32 {
        self.record.u32(S::MirDef, self.row)
    }

    pub fn promoted(&self) -> u32 {
        self.record.u32(S::MirFlags, self.row) & !schema::MIR_UNSUPPORTED
    }

    pub fn supported(&self) -> bool {
        self.record.u32(S::MirFlags, self.row) & schema::MIR_UNSUPPORTED == 0
    }

    pub fn arg_count(&self) -> u32 {
        self.record.u32(S::MirArgCount, self.row)
    }

    pub fn locals(&self) -> impl Iterator<Item = (u32, bool)> + 'r {
        let record = self.record;
        record.csr(S::MirLocalStart, self.row).map(move |local| {
            (
                record.u32(S::LocalTy, local),
                record.u8(S::LocalFlags, local) & schema::LOCAL_MUT != 0,
            )
        })
    }

    pub fn block_count(&self) -> usize {
        self.record.csr(S::MirBlockStart, self.row).len()
    }

    pub fn block(&self, block: u32) -> Block<'r, 'a> {
        let range = self.record.csr(S::MirBlockStart, self.row);
        let row = range.start + block as usize;
        assert!(row < range.end, "block {block} past the body");
        Block { record: self.record, row }
    }
}

#[derive(Clone, Copy)]
pub struct Block<'r, 'a> {
    record: &'r Record<'a>,
    row: usize,
}

impl<'r, 'a> Block<'r, 'a> {
    pub fn cleanup(&self) -> bool {
        self.record.u8(S::BlockFlags, self.row) & schema::BLOCK_CLEANUP != 0
    }

    pub fn ops(&self) -> BlockOps<'r, 'a> {
        BlockOps {
            decoder: Decoder::new(self.record, self.record.u32(S::BlockCode, self.row) as usize),
            done: false,
        }
    }
}

pub struct BlockOps<'r, 'a> {
    decoder: Decoder<'r, 'a>,
    done: bool,
}

impl<'r, 'a> Iterator for BlockOps<'r, 'a> {
    type Item = Op<'r, 'a>;

    fn next(&mut self) -> Option<Op<'r, 'a>> {
        if self.done {
            return None;
        }
        let op = self.decoder.op();
        if matches!(op, Op::Terminator(_)) {
            self.done = true;
        }
        Some(op)
    }
}

pub fn location_is_incoming(location: u32) -> bool {
    location == schema::LOCATION_INCOMING
}

pub fn no_block(block: u32) -> bool {
    block == NONE
}
