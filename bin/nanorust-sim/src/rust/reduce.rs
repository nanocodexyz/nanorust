use super::ast::{Expr, Function, Item, Kind, Program, Stmt, Ty};
use nanorust_sim_core::{Canary, armed};

pub struct Reducer<'a> {
    test: &'a mut dyn FnMut(&Program) -> bool,
    pub tests: usize,
    budget: usize,
}

impl<'a> Reducer<'a> {
    pub fn new(budget: usize, test: &'a mut dyn FnMut(&Program) -> bool) -> Reducer<'a> {
        Reducer { test, tests: 0, budget }
    }

    fn exhausted(&self) -> bool {
        self.tests >= self.budget
    }

    fn try_candidate(&mut self, current: &mut Program, candidate: Program) -> bool {
        if candidate == *current || self.exhausted() {
            return false;
        }
        self.tests += 1;
        if (self.test)(&candidate) {
            *current = candidate;
            return true;
        }
        false
    }

    pub fn reduce(&mut self, program: &Program) -> Program {
        let mut current = program.clone();
        if armed(Canary::SimReducerKeepsEverything) {
            return current;
        }
        loop {
            let mut progress = false;
            progress |= self.items(&mut current);
            progress |= self.statements(&mut current);
            progress |= self.blocks(&mut current);
            progress |= self.expressions(&mut current);
            if !progress || self.exhausted() {
                return current;
            }
        }
    }

    fn items(&mut self, current: &mut Program) -> bool {
        let mut progress = false;
        let mut index = current.items.len().saturating_sub(1);
        while index > 0 {
            index -= 1;
            let mut candidate = current.clone();
            candidate.items.remove(index);
            progress |= self.try_candidate(current, candidate);
        }
        progress
    }

    fn statements(&mut self, current: &mut Program) -> bool {
        let mut progress = false;
        let mut list = 0;
        while list < count_lists(current) && !self.exhausted() {
            let length = list_length(current, list);
            let mut size = length;
            while size >= 1 && !self.exhausted() {
                let mut start = 0;
                while start < list_length(current, list) && !self.exhausted() {
                    let mut candidate = current.clone();
                    with_list(&mut candidate, list, &mut |stmts| {
                        let end = (start + size).min(stmts.len());
                        stmts.drain(start..end);
                    });
                    if self.try_candidate(current, candidate) {
                        progress = true;
                    } else {
                        start += size;
                    }
                }
                size /= 2;
            }
            list += 1;
        }
        progress
    }

    fn blocks(&mut self, current: &mut Program) -> bool {
        let mut progress = false;
        let mut list = 0;
        while list < count_lists(current) && !self.exhausted() {
            let mut position = 0;
            while position < list_length(current, list) && !self.exhausted() {
                let parts = block_parts(current, list, position);
                let mut replaced = false;
                for part in 0..parts {
                    let mut candidate = current.clone();
                    with_list(&mut candidate, list, &mut |stmts| {
                        let Stmt::Block { parts, .. } = stmts[position].clone() else {
                            unreachable!("block")
                        };
                        stmts.splice(position..=position, parts[part].body.clone());
                    });
                    if self.try_candidate(current, candidate) {
                        progress = true;
                        replaced = true;
                        break;
                    }
                }
                if !replaced {
                    position += 1;
                }
            }
            list += 1;
        }
        progress
    }

    fn expressions(&mut self, current: &mut Program) -> bool {
        let mut progress = false;
        let mut node = 0;
        while node < count_exprs(current) && !self.exhausted() {
            let Some(expr) = expr_at(current, node) else { break };
            let mut replacements = Vec::new();
            if let Kind::Op(_, arguments) = &expr.kind {
                if let Some(simple) = zero_literal(&expr.ty) {
                    replacements.push(simple);
                }
                for argument in arguments {
                    if argument.ty == expr.ty {
                        replacements.push(argument.clone());
                    }
                }
            } else if let Some(simple) = zero_literal(&expr.ty)
                && simple != expr
            {
                replacements.push(simple);
            }
            for replacement in replacements {
                let mut candidate = current.clone();
                with_expr(&mut candidate, node, &mut |slot| *slot = replacement.clone());
                if self.try_candidate(current, candidate) {
                    progress = true;
                    break;
                }
            }
            node += 1;
        }
        progress
    }
}

pub fn zero_literal(ty: &Ty) -> Option<Expr> {
    let text = match ty {
        Ty::Int(int) => format!("0{}", int.name()),
        Ty::F32 => "0.0_f32".to_string(),
        Ty::F64 => "0.0_f64".to_string(),
        Ty::Bool => "false".to_string(),
        Ty::Char => "'a'".to_string(),
        Ty::String => "String::new()".to_string(),
        Ty::Vec(item) => format!("Vec::<{}>::new()", item.name()),
        Ty::Option(item) => format!("Option::<{}>::None", item.name()),
        Ty::BTreeMap(key, value) => format!("BTreeMap::<{}, {}>::new()", key.name(), value.name()),
        Ty::HashMap(key, value) => format!("FMap::<{}, {}>::default()", key.name(), value.name()),
        Ty::Boxed(item) => format!("Box::new({})", zero_literal(item)?.text()),
        Ty::Array(item, length) => format!("[{}; {length}]", zero_literal(item)?.text()),
        Ty::Tuple(items) => {
            let parts: Option<Vec<String>> = items.iter().map(|item| zero_literal(item).map(|expr| expr.text())).collect();
            format!("({},)", parts?.join(", "))
        }
        Ty::NonZero(int) => format!("NonZero::<{}>::MIN", int.name()),
        Ty::Struct(_) | Ty::Enum(_) | Ty::Dyn(_) | Ty::Closure(_, _) => return None,
    };
    Some(Expr::atom(ty.clone(), text))
}

fn functions_mut(program: &mut Program) -> Vec<&mut Function> {
    let mut out = Vec::new();
    for item in program.items.iter_mut() {
        match item {
            Item::Text(_) => {}
            Item::Function(function) => out.push(function),
            Item::Impl { functions, .. } => out.extend(functions.iter_mut()),
        }
    }
    out
}

fn visit_lists(stmts: &mut Vec<Stmt>, counter: &mut usize, target: usize, edit: &mut dyn FnMut(&mut Vec<Stmt>)) -> bool {
    if *counter == target {
        edit(stmts);
        return true;
    }
    *counter += 1;
    for stmt in stmts.iter_mut() {
        if let Stmt::Block { parts, .. } = stmt {
            for part in parts.iter_mut() {
                if visit_lists(&mut part.body, counter, target, edit) {
                    return true;
                }
            }
        }
    }
    false
}

fn with_list(program: &mut Program, target: usize, edit: &mut dyn FnMut(&mut Vec<Stmt>)) -> bool {
    let mut counter = 0;
    for function in functions_mut(program) {
        if visit_lists(&mut function.body, &mut counter, target, edit) {
            return true;
        }
    }
    false
}

fn count_lists(program: &Program) -> usize {
    let mut copy = program.clone();
    let mut counter = 0;
    for function in functions_mut(&mut copy) {
        visit_lists(&mut function.body, &mut counter, usize::MAX, &mut |_| {});
    }
    counter
}

fn list_length(program: &Program, target: usize) -> usize {
    let mut copy = program.clone();
    let mut length = 0;
    with_list(&mut copy, target, &mut |stmts| length = stmts.len());
    length
}

fn block_parts(program: &Program, target: usize, position: usize) -> usize {
    let mut copy = program.clone();
    let mut parts = 0;
    with_list(&mut copy, target, &mut |stmts| {
        if let Some(Stmt::Block { parts: found, .. }) = stmts.get(position) {
            parts = found.len();
        }
    });
    parts
}

fn visit_expr(expr: &mut Expr, counter: &mut usize, target: usize, edit: &mut dyn FnMut(&mut Expr)) -> bool {
    if *counter == target {
        edit(expr);
        return true;
    }
    *counter += 1;
    if let Kind::Op(_, arguments) = &mut expr.kind {
        for argument in arguments.iter_mut() {
            if visit_expr(argument, counter, target, edit) {
                return true;
            }
        }
    }
    false
}

fn visit_stmt_exprs(stmts: &mut [Stmt], counter: &mut usize, target: usize, edit: &mut dyn FnMut(&mut Expr)) -> bool {
    for stmt in stmts.iter_mut() {
        match stmt {
            Stmt::Let { init, .. } => {
                if visit_expr(init, counter, target, edit) {
                    return true;
                }
            }
            Stmt::Line { arguments, .. } => {
                for argument in arguments.iter_mut() {
                    if visit_expr(argument, counter, target, edit) {
                        return true;
                    }
                }
            }
            Stmt::Block { parts, .. } => {
                for part in parts.iter_mut() {
                    for argument in part.arguments.iter_mut() {
                        if visit_expr(argument, counter, target, edit) {
                            return true;
                        }
                    }
                    if visit_stmt_exprs(&mut part.body, counter, target, edit) {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn with_expr(program: &mut Program, target: usize, edit: &mut dyn FnMut(&mut Expr)) -> bool {
    let mut counter = 0;
    for function in functions_mut(program) {
        if visit_stmt_exprs(&mut function.body, &mut counter, target, edit) {
            return true;
        }
        if let Some(tail) = &mut function.tail
            && visit_expr(tail, &mut counter, target, edit)
        {
            return true;
        }
    }
    false
}

pub fn count_exprs(program: &Program) -> usize {
    let mut copy = program.clone();
    let mut counter = 0;
    for function in functions_mut(&mut copy) {
        visit_stmt_exprs(&mut function.body, &mut counter, usize::MAX, &mut |_| {});
        if let Some(tail) = &mut function.tail {
            visit_expr(tail, &mut counter, usize::MAX, &mut |_| {});
        }
    }
    counter
}

pub fn expr_at(program: &Program, target: usize) -> Option<Expr> {
    let mut copy = program.clone();
    let mut found = None;
    with_expr(&mut copy, target, &mut |expr| found = Some(expr.clone()));
    found
}

pub fn statements(program: &Program) -> usize {
    fn count(stmts: &[Stmt]) -> usize {
        stmts
            .iter()
            .map(|stmt| match stmt {
                Stmt::Block { parts, .. } => 1 + parts.iter().map(|part| count(&part.body)).sum::<usize>(),
                _ => 1,
            })
            .sum()
    }
    let mut copy = program.clone();
    functions_mut(&mut copy).iter().map(|function| count(&function.body)).sum()
}
