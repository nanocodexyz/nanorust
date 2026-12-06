#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Int {
    U8,
    U16,
    U32,
    U64,
    U128,
    Usize,
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
}

impl Int {
    pub const ALL: [Int; 12] = [
        Int::U8,
        Int::U16,
        Int::U32,
        Int::U64,
        Int::U128,
        Int::Usize,
        Int::I8,
        Int::I16,
        Int::I32,
        Int::I64,
        Int::I128,
        Int::Isize,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Int::U8 => "u8",
            Int::U16 => "u16",
            Int::U32 => "u32",
            Int::U64 => "u64",
            Int::U128 => "u128",
            Int::Usize => "usize",
            Int::I8 => "i8",
            Int::I16 => "i16",
            Int::I32 => "i32",
            Int::I64 => "i64",
            Int::I128 => "i128",
            Int::Isize => "isize",
        }
    }

    pub fn bits(self) -> u32 {
        match self {
            Int::U8 | Int::I8 => 8,
            Int::U16 | Int::I16 => 16,
            Int::U32 | Int::I32 => 32,
            Int::U64 | Int::I64 | Int::Usize | Int::Isize => 64,
            Int::U128 | Int::I128 => 128,
        }
    }

    pub fn signed(self) -> bool {
        matches!(self, Int::I8 | Int::I16 | Int::I32 | Int::I64 | Int::I128 | Int::Isize)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Ty {
    Int(Int),
    F32,
    F64,
    Bool,
    Char,
    Tuple(Vec<Ty>),
    Array(Box<Ty>, usize),
    Struct(usize),
    Enum(usize),
    Option(Box<Ty>),
    Boxed(Box<Ty>),
    Vec(Box<Ty>),
    String,
    BTreeMap(Int, Box<Ty>),
    HashMap(Int, Box<Ty>),
    Dyn(usize),
    Closure(Box<Ty>, Box<Ty>),
    NonZero(Int),
}

impl Ty {
    pub fn u64() -> Ty {
        Ty::Int(Int::U64)
    }

    pub fn usize() -> Ty {
        Ty::Int(Int::Usize)
    }

    pub fn name(&self) -> String {
        match self {
            Ty::Int(int) => int.name().to_string(),
            Ty::F32 => "f32".to_string(),
            Ty::F64 => "f64".to_string(),
            Ty::Bool => "bool".to_string(),
            Ty::Char => "char".to_string(),
            Ty::Tuple(items) => {
                let names: Vec<String> = items.iter().map(Ty::name).collect();
                format!("({},)", names.join(", "))
            }
            Ty::Array(item, length) => format!("[{}; {length}]", item.name()),
            Ty::Struct(index) => format!("S{index}"),
            Ty::Enum(index) => format!("E{index}"),
            Ty::Option(item) => format!("Option<{}>", item.name()),
            Ty::Boxed(item) => format!("Box<{}>", item.name()),
            Ty::Vec(item) => format!("Vec<{}>", item.name()),
            Ty::String => "String".to_string(),
            Ty::BTreeMap(key, value) => format!("BTreeMap<{}, {}>", key.name(), value.name()),
            Ty::HashMap(key, value) => format!("FMap<{}, {}>", key.name(), value.name()),
            Ty::Dyn(index) => format!("Box<dyn T{index}>"),
            Ty::Closure(argument, result) => format!("impl Fn({}) -> {}", argument.name(), result.name()),
            Ty::NonZero(int) => format!("NonZero<{}>", int.name()),
        }
    }

    pub fn int(&self) -> Option<Int> {
        match self {
            Ty::Int(int) => Some(*int),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Kind {
    Atom(String),
    Op(String, Vec<Expr>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Expr {
    pub ty: Ty,
    pub kind: Kind,
}

impl Expr {
    pub fn atom(ty: Ty, text: impl Into<String>) -> Expr {
        Expr {
            ty,
            kind: Kind::Atom(text.into()),
        }
    }

    pub fn op(ty: Ty, template: impl Into<String>, arguments: Vec<Expr>) -> Expr {
        let template = template.into();
        assert!(arguments.len() <= 10, "templates name at most ten arguments");
        Expr {
            ty,
            kind: Kind::Op(template, arguments),
        }
    }

    pub fn print(&self, out: &mut String) {
        match &self.kind {
            Kind::Atom(text) => out.push_str(text),
            Kind::Op(template, arguments) => fill(template, arguments, out),
        }
    }

    pub fn text(&self) -> String {
        let mut out = String::new();
        self.print(&mut out);
        out
    }
}

pub fn fill(template: &str, arguments: &[Expr], out: &mut String) {
    let bytes = template.as_bytes();
    let mut index = 0;
    while index < bytes.len() {
        if bytes[index] == b'$' && index + 1 < bytes.len() && bytes[index + 1].is_ascii_digit() {
            let slot = usize::from(bytes[index + 1] - b'0');
            assert!(slot < arguments.len(), "template {template} names a missing argument {slot}");
            arguments[slot].print(out);
            index += 2;
        } else {
            let start = index;
            index += 1;
            while index < bytes.len() && bytes[index] != b'$' {
                index += 1;
            }
            out.push_str(&template[start..index]);
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Part {
    pub head: String,
    pub arguments: Vec<Expr>,
    pub body: Vec<Stmt>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Stmt {
    Let { name: String, mutable: bool, ty: Ty, init: Expr },
    Line { template: String, arguments: Vec<Expr> },
    Block { parts: Vec<Part>, tail: String },
}

impl Stmt {
    pub fn line(template: impl Into<String>, arguments: Vec<Expr>) -> Stmt {
        Stmt::Line {
            template: template.into(),
            arguments,
        }
    }

    pub fn print(&self, depth: usize, out: &mut String) {
        indent(depth, out);
        match self {
            Stmt::Let { name, mutable, ty, init } => {
                out.push_str("let ");
                if *mutable {
                    out.push_str("mut ");
                }
                out.push_str(name);
                if !matches!(ty, Ty::Closure(_, _)) {
                    out.push_str(": ");
                    out.push_str(&ty.name());
                }
                out.push_str(" = ");
                init.print(out);
                out.push_str(";\n");
            }
            Stmt::Line { template, arguments } => {
                fill(template, arguments, out);
                out.push('\n');
            }
            Stmt::Block { parts, tail } => {
                for (index, part) in parts.iter().enumerate() {
                    if index > 0 {
                        out.push(' ');
                    }
                    fill(&part.head, &part.arguments, out);
                    out.push_str(" {\n");
                    for stmt in &part.body {
                        stmt.print(depth + 1, out);
                    }
                    indent(depth, out);
                    out.push('}');
                }
                out.push_str(tail);
                out.push('\n');
            }
        }
    }
}

fn indent(depth: usize, out: &mut String) {
    for _ in 0..depth {
        out.push_str("    ");
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Function {
    pub signature: String,
    pub body: Vec<Stmt>,
    pub tail: Option<Expr>,
}

impl Function {
    pub fn print(&self, depth: usize, out: &mut String) {
        indent(depth, out);
        out.push_str(&self.signature);
        out.push_str(" {\n");
        for stmt in &self.body {
            stmt.print(depth + 1, out);
        }
        if let Some(tail) = &self.tail {
            indent(depth + 1, out);
            tail.print(out);
            out.push('\n');
        }
        indent(depth, out);
        out.push_str("}\n");
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Item {
    Text(String),
    Function(Function),
    Impl { head: String, functions: Vec<Function> },
}

#[derive(Clone, Debug, PartialEq)]
pub struct Program {
    pub overflow_checks: bool,
    pub codegen_units: u32,
    pub debuginfo: u32,
    pub items: Vec<Item>,
}

impl Program {
    pub fn source(&self) -> String {
        Program::print(self.items.iter())
    }

    pub fn split_sources(&self) -> (String, String) {
        let main = self.items.len() - 1;
        assert!(
            matches!(&self.items[main], Item::Function(function) if function.signature == "fn main()"),
            "main comes last"
        );
        let library = Program::print(self.items[..main].iter());
        let header = match &self.items[0] {
            Item::Text(text) => text.clone(),
            _ => String::new(),
        };
        let binary = format!("{header}\nuse genlib::*;\n\n{}", Program::print(self.items[main..].iter()));
        (library, binary)
    }

    pub fn print<'a>(items: impl Iterator<Item = &'a Item>) -> String {
        let mut out = String::new();
        for item in items {
            match item {
                Item::Text(text) => out.push_str(text),
                Item::Function(function) => function.print(0, &mut out),
                Item::Impl { head, functions } => {
                    out.push_str(head);
                    out.push_str(" {\n");
                    for function in functions {
                        function.print(1, &mut out);
                    }
                    out.push_str("}\n");
                }
            }
            out.push('\n');
        }
        out
    }
}
