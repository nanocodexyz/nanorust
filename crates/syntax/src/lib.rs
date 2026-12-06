pub mod ast;
pub mod builtin;
pub mod crate_expand;
pub mod crate_table;
pub mod expand;
pub mod expr;
pub mod hash;
pub mod identity;
pub mod lex;
pub mod parse;
pub mod pp;
pub mod resolve;
pub mod spans;
pub mod token;

pub use ast::{Ast, Category, N, ParseError};
pub use lex::{LexError, Tokens, lex, line_starts};
pub use parse::parse;
pub use token::{Edition, T};

#[derive(Default)]
pub struct File {
    pub tokens: Tokens,
    pub ast: Ast,
}

impl File {
    pub fn parse(&mut self, source: &str, edition: Edition) -> Option<ParseError> {
        lex(source, edition, &mut self.tokens);
        parse(&self.tokens, source, edition, &mut self.ast);
        self.ast.error
    }
}

pub use lex::hash_neutral;
