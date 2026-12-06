use nanorust_syntax::{Ast, Tokens};
use std::fmt::Write;

pub fn tree(source: &str, tokens: &Tokens, ast: &Ast, out: &mut String) {
    let mut children = Vec::new();
    let mut stack: Vec<(u32, u32)> = vec![(ast.root(), 0)];
    while let Some((node, depth)) = stack.pop() {
        let lo = ast.lo[node as usize] as usize;
        let hi = ast.hi[node as usize] as usize;
        let text = if lo < hi && hi <= tokens.start.len() {
            let start = tokens.start[lo] as usize;
            let end = tokens.end[hi - 1] as usize;
            let snippet = &source[start..end];
            let snippet: String = snippet.chars().take(40).map(|c| if c == '\n' { ' ' } else { c }).collect();
            snippet
        } else {
            String::new()
        };
        let _ = writeln!(
            out,
            "{:indent$}{node} {:?} [{lo},{hi}) {text}",
            "",
            ast.kind[node as usize],
            indent = depth as usize * 2
        );
        ast.children(node, &mut children);
        for child in children.iter().rev() {
            stack.push((*child, depth + 1));
        }
    }
}
