use crate::compile::Compiler;
use crate::encode::Encoder;
use crate::inst::{AluOp, Inst, Mem};
use crate::lower::{Lowered, RelocTarget, unsupported};
use crate::regs::{Gpr, Width};
use nanorust_ir::{BinaryOp, CastOp, FuncId, IntCC, Module, SymbolRef, Type, UnaryOp, parse_module};

pub const SLOT_MARKER_BASE: u32 = 0x3A5A_0000;
pub const SLOT_MARKER_STEP: u32 = 0x40;
pub const IMM32_MARKER: i64 = 0x3C6C_5E01;
pub const IMM64_MARKER: i64 = 0x3C6C_5E02_7A1B_2C03;
pub const STENCIL_OPERANDS_MAX: usize = 8;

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

struct Text {
    slots: Vec<Type>,
    body: String,
    next: u32,
}

impl Text {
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

fn module_text(shape: &Shape, imm: i64) -> Lowered<String> {
    let mut text = Text {
        slots: Vec::new(),
        body: String::new(),
        next: 0,
    };
    let mut imports = String::new();
    match shape {
        Shape::Binary { op, ty } => {
            let left = text.load(*ty);
            let right = text.load(*ty);
            let result = text.value();
            text.line(format!("{result} = {op}.{ty} {left}, {right}"));
            text.store(&result, *ty);
        }
        Shape::Unary { op, ty } => {
            let arg = text.load(*ty);
            let result = text.value();
            text.line(format!("{result} = {op}.{ty} {arg}"));
            text.store(&result, *ty);
        }
        Shape::Icmp { cond, ty } => {
            let left = text.load(*ty);
            let right = text.load(*ty);
            let result = text.value();
            text.line(format!("{result} = icmp {cond} {left}, {right}"));
            text.store(&result, Type::I8);
        }
        Shape::Cast { op, from, to } => {
            let arg = text.load(*from);
            let result = text.value();
            text.line(format!("{result} = {op}.{to} {arg}"));
            text.store(&result, *to);
        }
        Shape::Select { ty } => {
            let cond = text.load(Type::I8);
            let left = text.load(*ty);
            let right = text.load(*ty);
            let result = text.value();
            text.line(format!("{result} = select.{ty} {cond}, {left}, {right}"));
            text.store(&result, *ty);
        }
        Shape::Const { ty, .. } => {
            if !matches!(ty, Type::I32 | Type::I64 | Type::Ptr) {
                return unsupported(format!("constant stencil of {ty}"));
            }
            let result = text.value();
            text.line(format!("{result} = iconst.{ty} {imm}"));
            text.store(&result, *ty);
        }
        Shape::Copy { ty } => {
            let arg = text.load(*ty);
            text.store(&arg, *ty);
        }
        Shape::Load { ty, offset } => {
            let pointer = text.load(Type::Ptr);
            let result = text.value();
            text.line(format!("{result} = load.{ty} [{pointer} + {offset}] align 1"));
            text.store(&result, *ty);
        }
        Shape::Store { ty, offset } => {
            let pointer = text.load(Type::Ptr);
            let value = text.load(*ty);
            text.line(format!("store {value}, [{pointer} + {offset}] align 1"));
        }
        Shape::Call { params, ret } => {
            let args: Vec<String> = params.iter().map(|ty| text.load(*ty)).collect();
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
                    text.store(&result, *ty);
                }
                None => text.line(format!("call f1({})", args.join(", "))),
            }
        }
        Shape::Brif | Shape::Jump => unreachable!("control stencils are encoded directly"),
    }
    if text.slots.len() > STENCIL_OPERANDS_MAX {
        return unsupported("stencil with more operands than STENCIL_OPERANDS_MAX");
    }
    let mut out = String::from("func f0 \"__stencil\" local default c () -> () {\n");
    for (index, ty) in text.slots.iter().enumerate() {
        out.push_str(&format!("    ss{index} = slot {} align 8\n", slot_bytes(*ty)));
    }
    out.push_str("block0:\n");
    out.push_str(&text.body);
    out.push_str("    return\n}\n");
    out.push_str(&imports);
    Ok(out)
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

fn control(shape: &Shape) -> Stencil {
    let mut encoder = Encoder::new();
    let mut holes = Vec::new();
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
    Stencil { code, holes }
}

pub fn module_for(shape: &Shape, imm: i64) -> Lowered<Module> {
    if matches!(shape, Shape::Brif | Shape::Jump) {
        return unsupported("control stencils have no IR body");
    }
    let text = module_text(shape, imm)?;
    parse_module(&text).map_err(|error| crate::lower::Unsupported {
        what: format!("stencil IR does not parse: {error:?}"),
    })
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
    if matches!(shape, Shape::Brif | Shape::Jump) {
        return Ok(control(shape));
    }
    let marker = match shape {
        Shape::Const { wide: true, .. } => IMM64_MARKER,
        _ => IMM32_MARKER,
    };
    let module = module_for(shape, marker)?;
    let slots = module.func(FuncId::new(0)).body.as_ref().map_or(0, |body| body.slots.len());
    let markers: Vec<u32> = (0..slots).map(slot_marker).collect();
    let compiled = Compiler::new().compile_stencil(&module, FuncId::new(0), &markers)?;
    let mut holes = Vec::new();
    for (operand, marker) in markers.iter().enumerate() {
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
    })
}
