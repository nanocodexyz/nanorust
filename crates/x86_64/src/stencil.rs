use crate::compile::{Compiler, StencilRewire};
use crate::encode::Encoder;
use crate::inst::{AluOp, Inst, Mem};
use crate::lower::{Lowered, RelocTarget, unsupported};
use crate::regs::{Gpr, Width};
pub use nanorust_codegen::{PReg, PRegSet};
use nanorust_ir::{
    AtomicOrdering, BinaryOp, CastOp, FloatCC, FuncId, IntCC, Module, OverflowOp, RmwOp, SymbolRef, Type, UnaryOp, parse_module,
};

pub const SLOT_MARKER_BASE: u32 = 0x3A5A_0000;
pub const SLOT_MARKER_STEP: u32 = 0x40;
pub const IMM32_MARKER: i64 = 0x3C6C_5E01;
pub const IMM64_MARKER: i64 = 0x3C6C_5E02_7A1B_2C03;
pub const STENCIL_OPERANDS_MAX: usize = 8;
pub const STENCIL_PARAM_BASE: usize = 900;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HoleKind {
    Slot { operand: u8 },
    Imm32,
    Imm64,
    Call,
    Target,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Hole {
    pub offset: u32,
    pub size: u8,
    pub kind: HoleKind,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Stencil {
    pub code: Vec<u8>,
    pub holes: Vec<Hole>,
    pub writes: PRegSet,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Place {
    Slot,
    Reg(PReg),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Pins {
    pub places: Vec<Place>,
    pub scratch: PRegSet,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Shape {
    Binary { op: BinaryOp, ty: Type },
    Unary { op: UnaryOp, ty: Type },
    Icmp { cond: IntCC, ty: Type },
    Cast { op: CastOp, from: Type, to: Type },
    Select { ty: Type },
    Const { ty: Type, wide: bool },
    Copy { ty: Type },
    Load { ty: Type, offset: i32 },
    Store { ty: Type, offset: i32 },
    Call { params: Vec<Type>, ret: Option<Type> },
    Fcmp { cond: FloatCC, ty: Type },
    Overflow { op: OverflowOp, ty: Type },
    Memcpy { len: u32 },
    Memset { len: u32 },
    AtomicLoad { ty: Type, order: AtomicOrdering },
    AtomicStore { ty: Type, order: AtomicOrdering },
    AtomicRmw { ty: Type, op: RmwOp, order: AtomicOrdering },
    AtomicCas { ty: Type, order: AtomicOrdering },
    Brif,
    Jump,
}

fn slot_bytes(ty: Type) -> u32 {
    if ty == Type::I128 || ty == Type::V128 { 16 } else { 8 }
}

pub fn slot_marker(operand: usize) -> u32 {
    assert!(operand < STENCIL_OPERANDS_MAX, "stencil operand index in range");
    SLOT_MARKER_BASE + SLOT_MARKER_STEP * operand as u32
}

struct Text<'a> {
    slots: Vec<Type>,
    slot_owner: Vec<usize>,
    params: Vec<Type>,
    returns: Vec<Type>,
    places: &'a [Place],
    place: usize,
    body: String,
    next: u32,
}

impl Text<'_> {
    fn next_place(&mut self) -> (usize, Place) {
        let index = self.place;
        self.place += 1;
        (index, self.places.get(index).copied().unwrap_or(Place::Slot))
    }

    fn input(&mut self, ty: Type) -> String {
        let (index, place) = self.next_place();
        match place {
            Place::Slot => {
                self.slot_owner.push(index);
                self.load(ty)
            }
            Place::Reg(_) => {
                self.params.push(ty);
                format!("v{}", STENCIL_PARAM_BASE + self.params.len() - 1)
            }
        }
    }

    fn output(&mut self, value: &str, ty: Type) {
        self.outputs(&[(value, ty)]);
    }

    fn outputs(&mut self, values: &[(&str, Type)]) {
        let mut returned: Vec<&str> = Vec::new();
        for &(value, ty) in values {
            let (index, place) = self.next_place();
            match place {
                Place::Slot => {
                    self.slot_owner.push(index);
                    self.store(value, ty);
                }
                Place::Reg(_) => {
                    self.returns.push(ty);
                    returned.push(value);
                }
            }
        }
        if !returned.is_empty() {
            self.line(format!("return {}", returned.join(", ")));
        }
    }

    fn value(&mut self) -> String {
        self.next += 1;
        format!("v{}", self.next - 1)
    }

    fn slot(&mut self, ty: Type) -> usize {
        self.slots.push(ty);
        self.slots.len() - 1
    }

    fn load(&mut self, ty: Type) -> String {
        let slot = self.slot(ty);
        let address = self.value();
        let value = self.value();
        self.body.push_str(&format!(
            "    {address} = stack_addr ss{slot} + 0\n    {value} = load.{ty} [{address} + 0] align 8\n"
        ));
        value
    }

    fn store(&mut self, value: &str, ty: Type) {
        let slot = self.slot(ty);
        let address = self.value();
        self.body.push_str(&format!(
            "    {address} = stack_addr ss{slot} + 0\n    store {value}, [{address} + 0] align 8\n"
        ));
    }

    fn line(&mut self, text: String) {
        self.body.push_str("    ");
        self.body.push_str(&text);
        self.body.push('\n');
    }
}

fn module_text(shape: &Shape, imm: i64, places: &[Place]) -> Lowered<(String, Vec<usize>)> {
    let mut text = Text {
        slots: Vec::new(),
        slot_owner: Vec::new(),
        params: Vec::new(),
        returns: Vec::new(),
        places,
        place: 0,
        body: String::new(),
        next: 0,
    };
    let mut imports = String::new();
    match shape {
        Shape::Binary { op, ty } => {
            let left = text.input(*ty);
            let right = text.input(*ty);
            let result = text.value();
            text.line(format!("{result} = {op}.{ty} {left}, {right}"));
            text.output(&result, *ty);
        }
        Shape::Unary { op, ty } => {
            let arg = text.input(*ty);
            let result = text.value();
            text.line(format!("{result} = {op}.{ty} {arg}"));
            text.output(&result, *ty);
        }
        Shape::Icmp { cond, ty } => {
            let left = text.input(*ty);
            let right = text.input(*ty);
            let result = text.value();
            text.line(format!("{result} = icmp {cond} {left}, {right}"));
            text.output(&result, Type::I8);
        }
        Shape::Cast { op, from, to } => {
            let arg = text.input(*from);
            let result = text.value();
            text.line(format!("{result} = {op}.{to} {arg}"));
            text.output(&result, *to);
        }
        Shape::Select { ty } => {
            let cond = text.input(Type::I8);
            let left = text.input(*ty);
            let right = text.input(*ty);
            let result = text.value();
            text.line(format!("{result} = select.{ty} {cond}, {left}, {right}"));
            text.output(&result, *ty);
        }
        Shape::Const { ty, .. } => {
            if !matches!(ty, Type::I32 | Type::I64 | Type::Ptr) {
                return unsupported(format!("constant stencil of {ty}"));
            }
            let result = text.value();
            text.line(format!("{result} = iconst.{ty} {imm}"));
            text.output(&result, *ty);
        }
        Shape::Copy { ty } => {
            let arg = text.input(*ty);
            text.output(&arg, *ty);
        }
        Shape::Load { ty, offset } => {
            let pointer = text.input(Type::Ptr);
            let result = text.value();
            text.line(format!("{result} = load.{ty} [{pointer} + {offset}] align 1"));
            text.output(&result, *ty);
        }
        Shape::Store { ty, offset } => {
            let pointer = text.input(Type::Ptr);
            let value = text.input(*ty);
            text.line(format!("store {value}, [{pointer} + {offset}] align 1"));
        }
        Shape::Call { params, ret } => {
            if places.iter().any(|place| *place != Place::Slot) {
                return unsupported("call stencils take their operands from slots");
            }
            let args: Vec<String> = params.iter().map(|ty| text.input(*ty)).collect();
            let param_list: Vec<String> = params.iter().map(|ty| ty.to_string()).collect();
            let ret_list = ret.map(|ty| ty.to_string()).unwrap_or_default();
            imports = format!(
                "func f1 \"__stencil_callee\" import default c ({}) -> ({ret_list})\n",
                param_list.join(", ")
            );
            match ret {
                Some(ty) => {
                    let result = text.value();
                    text.line(format!("{result} = call f1({})", args.join(", ")));
                    text.output(&result, *ty);
                }
                None => text.line(format!("call f1({})", args.join(", "))),
            }
        }
        Shape::Fcmp { cond, ty } => {
            let left = text.input(*ty);
            let right = text.input(*ty);
            let result = text.value();
            text.line(format!("{result} = fcmp {cond} {left}, {right}"));
            text.output(&result, Type::I8);
        }
        Shape::Overflow { op, ty } => {
            let left = text.input(*ty);
            let right = text.input(*ty);
            let result = text.value();
            let flag = text.value();
            text.line(format!("{result}, {flag} = {op}.{ty} {left}, {right}"));
            text.outputs(&[(&result, *ty), (&flag, Type::I8)]);
        }
        Shape::Memcpy { len } | Shape::Memset { len } => {
            let dst = text.input(Type::Ptr);
            let source = if matches!(shape, Shape::Memcpy { .. }) {
                text.input(Type::Ptr)
            } else {
                text.input(Type::I8)
            };
            let length = text.value();
            text.line(format!("{length} = iconst.i64 {len}"));
            let name = if matches!(shape, Shape::Memcpy { .. }) {
                "memcpy"
            } else {
                "memset"
            };
            text.line(format!("{name} {dst}, {source}, {length}"));
        }
        Shape::AtomicLoad { ty, order } => {
            let address = text.input(Type::Ptr);
            let result = text.value();
            text.line(format!("{result} = atomic_load.{ty} {order} {address}"));
            text.output(&result, *ty);
        }
        Shape::AtomicStore { ty, order } => {
            let value = text.input(*ty);
            let address = text.input(Type::Ptr);
            text.line(format!("atomic_store {order} {value}, {address}"));
        }
        Shape::AtomicRmw { ty, op, order } => {
            let address = text.input(Type::Ptr);
            let value = text.input(*ty);
            let result = text.value();
            text.line(format!("{result} = atomic_rmw.{ty} {op} {order} {address}, {value}"));
            text.output(&result, *ty);
        }
        Shape::AtomicCas { ty, order } => {
            let address = text.input(Type::Ptr);
            let expected = text.input(*ty);
            let replacement = text.input(*ty);
            let old = text.value();
            let flag = text.value();
            text.line(format!(
                "{old}, {flag} = atomic_cas.{ty} {order} {order} {address}, {expected}, {replacement}"
            ));
            text.outputs(&[(&old, *ty), (&flag, Type::I8)]);
        }
        Shape::Brif | Shape::Jump => unreachable!("control stencils are encoded directly"),
    }
    if text.slots.len() > STENCIL_OPERANDS_MAX {
        return unsupported("stencil with more operands than STENCIL_OPERANDS_MAX");
    }
    if text.place < places.len() {
        return unsupported("more pinned places than the shape has operands");
    }
    let params: Vec<String> = text.params.iter().map(|ty| ty.to_string()).collect();
    let returns: Vec<String> = text.returns.iter().map(|ty| ty.to_string()).collect();
    let mut out = format!(
        "func f0 \"__stencil\" local default c ({}) -> ({}) {{\n",
        params.join(", "),
        returns.join(", ")
    );
    for (index, ty) in text.slots.iter().enumerate() {
        out.push_str(&format!("    ss{index} = slot {} align 8\n", slot_bytes(*ty)));
    }
    let block_params: Vec<String> = text
        .params
        .iter()
        .enumerate()
        .map(|(index, ty)| format!("v{}: {ty}", STENCIL_PARAM_BASE + index))
        .collect();
    out.push_str(&format!("block0({}):\n", block_params.join(", ")));
    out.push_str(&text.body);
    if text.returns.is_empty() {
        out.push_str("    return\n");
    }
    out.push_str("}\n");
    out.push_str(&imports);
    Ok((out, text.slot_owner))
}

fn find_all(code: &[u8], pattern: &[u8]) -> Vec<u32> {
    if code.len() < pattern.len() {
        return Vec::new();
    }
    (0..=code.len() - pattern.len())
        .filter(|start| &code[*start..*start + pattern.len()] == pattern)
        .map(|start| start as u32)
        .collect()
}

fn control(shape: &Shape, condition: Place) -> Lowered<Stencil> {
    let mut encoder = Encoder::new();
    let mut holes = Vec::new();
    if let (Shape::Brif, Place::Reg(preg)) = (shape, condition) {
        if preg.class() != nanorust_codegen::RegClass::Int {
            return unsupported("a branch condition lives in a general register");
        }
        let gpr = Gpr::from_number(preg.hardware());
        encoder.emit(&Inst::TestRR {
            width: Width::W8,
            dst: gpr,
            src: gpr,
        });
        assert!(encoder.finish().is_ok(), "a test encodes");
        let mut code = encoder.bytes.clone();
        code.extend_from_slice(&[0x0f, 0x85]);
        holes.push(Hole {
            offset: code.len() as u32,
            size: 4,
            kind: HoleKind::Target,
        });
        code.extend_from_slice(&[0; 4]);
        return Ok(Stencil {
            code,
            holes,
            writes: PRegSet::EMPTY,
        });
    }
    if *shape == Shape::Brif {
        encoder.emit(&Inst::AluMI {
            op: AluOp::Cmp,
            width: Width::W8,
            dst: Mem::base(Gpr::Rsp, slot_marker(0) as i32),
            imm: 0,
        });
        assert!(encoder.finish().is_ok(), "a compare encodes");
    }
    let mut code = encoder.bytes.clone();
    if *shape == Shape::Brif {
        let at = find_all(&code, &slot_marker(0).to_le_bytes());
        assert!(at.len() == 1, "the condition slot appears once");
        holes.push(Hole {
            offset: at[0],
            size: 4,
            kind: HoleKind::Slot { operand: 0 },
        });
        code.extend_from_slice(&[0x0f, 0x85]);
    } else {
        code.push(0xe9);
    }
    holes.push(Hole {
        offset: code.len() as u32,
        size: 4,
        kind: HoleKind::Target,
    });
    code.extend_from_slice(&[0; 4]);
    Ok(Stencil {
        code,
        holes,
        writes: PRegSet::EMPTY,
    })
}

pub fn module_for(shape: &Shape, imm: i64) -> Lowered<Module> {
    if matches!(shape, Shape::Brif | Shape::Jump) {
        return unsupported("control stencils have no IR body");
    }
    module_with(shape, imm, &[]).map(|(module, _)| module)
}

pub fn results_of(shape: &Shape) -> usize {
    match shape {
        Shape::Store { .. }
        | Shape::Call { ret: None, .. }
        | Shape::Memcpy { .. }
        | Shape::Memset { .. }
        | Shape::AtomicStore { .. }
        | Shape::Brif
        | Shape::Jump => 0,
        Shape::Overflow { .. } | Shape::AtomicCas { .. } => 2,
        _ => 1,
    }
}

pub fn operands_of(shape: &Shape) -> usize {
    match shape {
        Shape::Const { .. } | Shape::Jump => 0,
        Shape::Unary { .. } | Shape::Copy { .. } | Shape::Cast { .. } | Shape::Load { .. } | Shape::AtomicLoad { .. } | Shape::Brif => 1,
        Shape::Binary { .. }
        | Shape::Icmp { .. }
        | Shape::Fcmp { .. }
        | Shape::Overflow { .. }
        | Shape::Store { .. }
        | Shape::Memcpy { .. }
        | Shape::Memset { .. }
        | Shape::AtomicStore { .. }
        | Shape::AtomicRmw { .. } => 2,
        Shape::Select { .. } | Shape::AtomicCas { .. } => 3,
        Shape::Call { params, .. } => params.len(),
    }
}

pub fn reference_module(shape: &Shape, imm: i64) -> Lowered<Module> {
    let (_, outputs) = reference_places(shape);
    module_with(shape, imm, &outputs).map(|(module, _)| module)
}

fn reference_places(shape: &Shape) -> (usize, Vec<Place>) {
    let operands = operands_of(shape);
    let pin = PReg::from_index(0);
    (operands, vec![Place::Reg(pin); operands + results_of(shape)])
}

fn module_with(shape: &Shape, imm: i64, places: &[Place]) -> Lowered<(Module, Vec<usize>)> {
    let (text, owners) = module_text(shape, imm, places)?;
    let module = parse_module(&text).map_err(|error| crate::lower::Unsupported {
        what: format!("stencil IR does not parse: {error:?}"),
    })?;
    Ok((module, owners))
}

pub fn patch(stencil: &Stencil, slots: &[u32], imm: i64) -> Vec<u8> {
    let mut code = stencil.code.clone();
    for hole in &stencil.holes {
        let at = hole.offset as usize;
        match hole.kind {
            HoleKind::Slot { operand } => code[at..at + 4].copy_from_slice(&slots[operand as usize].to_le_bytes()),
            HoleKind::Imm32 => code[at..at + 4].copy_from_slice(&(imm as i32).to_le_bytes()),
            HoleKind::Imm64 => code[at..at + 8].copy_from_slice(&imm.to_le_bytes()),
            HoleKind::Call | HoleKind::Target => {}
        }
    }
    code
}

pub fn compile(shape: &Shape) -> Lowered<Stencil> {
    compile_pinned(
        shape,
        &Pins {
            places: Vec::new(),
            scratch: PRegSet::EMPTY,
        },
    )
}

pub fn compile_pinned(shape: &Shape, pins: &Pins) -> Lowered<Stencil> {
    if matches!(shape, Shape::Brif | Shape::Jump) {
        return control(shape, pins.places.first().copied().unwrap_or(Place::Slot));
    }
    let marker = match shape {
        Shape::Const { wide: true, .. } => IMM64_MARKER,
        _ => IMM32_MARKER,
    };
    let (module, owners) = module_with(shape, marker, &pins.places)?;
    let markers: Vec<u32> = owners.iter().map(|owner| slot_marker(*owner)).collect();
    let mut inputs: Vec<PReg> = Vec::new();
    let mut outputs: Vec<PReg> = Vec::new();
    let produced = results_of(shape);
    let first_output = pins.places.len().saturating_sub(produced);
    for (index, place) in pins.places.iter().enumerate() {
        if let Place::Reg(preg) = place {
            if index >= first_output {
                outputs.push(*preg);
            } else {
                inputs.push(*preg);
            }
        }
    }
    let pinned = !pins.places.is_empty();
    let mut allowed = pins.scratch;
    for preg in inputs.iter().chain(outputs.iter()) {
        allowed.insert(*preg);
    }
    let rewire = StencilRewire {
        inputs,
        outputs,
        scratch: if pinned { Some(allowed) } else { None },
    };
    let mut compiler = Compiler::new();
    let compiled = compiler.compile_stencil_rewired(&module, FuncId::new(0), &markers, &rewire)?;
    let writes = compiler.stencil_writes;
    let mut holes = Vec::new();
    for (position, marker) in markers.iter().enumerate() {
        let operand = owners[position];
        for offset in find_all(&compiled.code, &marker.to_le_bytes()) {
            let shifted = u32::from(nanorust_sim_core::armed(nanorust_sim_core::Canary::X86StencilHoleOffset));
            holes.push(Hole {
                offset: offset + shifted,
                size: 4,
                kind: HoleKind::Slot { operand: operand as u8 },
            });
        }
    }
    if let Shape::Const { wide, .. } = shape {
        let (pattern, size, kind) = if *wide {
            (IMM64_MARKER.to_le_bytes().to_vec(), 8, HoleKind::Imm64)
        } else {
            ((IMM32_MARKER as i32).to_le_bytes().to_vec(), 4, HoleKind::Imm32)
        };
        let found = find_all(&compiled.code, &pattern);
        if found.len() != 1 {
            return unsupported("constant stencil without exactly one immediate");
        }
        holes.push(Hole {
            offset: found[0],
            size,
            kind,
        });
    }
    for reloc in &compiled.relocs {
        match reloc.target {
            RelocTarget::Symbol(SymbolRef::Func(func)) if func == FuncId::new(1) => holes.push(Hole {
                offset: reloc.offset,
                size: 4,
                kind: HoleKind::Call,
            }),
            _ => return unsupported("stencil needs a relocation other than its callee"),
        }
    }
    holes.sort_by_key(|hole| hole.offset);
    let expected_slots = markers.len();
    let found_slots = holes.iter().filter(|hole| matches!(hole.kind, HoleKind::Slot { .. })).count();
    if found_slots < expected_slots {
        return unsupported("stencil lost a slot operand");
    }
    Ok(Stencil {
        code: compiled.code,
        holes,
        writes,
    })
}
