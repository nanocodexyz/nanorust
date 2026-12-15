pub mod borrowck;
pub mod check;
pub mod collect;
pub mod deps;
pub mod derive;
pub mod dump;
pub mod import;
pub mod layout;
pub mod lower;
pub mod macros;
pub mod program;
pub mod splice;
pub mod syn;
pub mod ty;
pub mod world;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    Unsupported(&'static str, u32),
    Type(String, u32),
    Missing(String),
}

impl Error {
    pub fn what(&self) -> &str {
        match self {
            Error::Unsupported(what, _) => what,
            Error::Type(what, _) => what,
            Error::Missing(what) => what,
        }
    }

    pub fn node(&self) -> u32 {
        match self {
            Error::Unsupported(_, node) | Error::Type(_, node) => *node,
            Error::Missing(_) => u32::MAX,
        }
    }
}

pub type R<T> = Result<T, Error>;

pub fn unsupported<T>(what: &'static str, node: u32) -> R<T> {
    Err(Error::Unsupported(what, node))
}

pub fn type_error<T>(what: impl Into<String>, node: u32) -> R<T> {
    Err(Error::Type(what.into(), node))
}
pub mod patch;
pub mod pool;
pub mod verdict;
