mod api;
pub mod mir;
mod mir_text;
mod read;
pub mod schema;
pub mod section;
mod text;
mod universe;
mod write;

pub use read::{IndexedRecord, Record, RecordError, RecordIndex};
pub use section::S;
pub use text::{Text, render};
pub use universe::{Def, Universe, UniverseError};
pub use write::Builder;

pub const MAGIC: [u8; 8] = *b"NREXPRT1";
pub const VERSION: u32 = 1;
pub const HEADER_BYTES: usize = 32;
pub const SECTION_ENTRY_BYTES: usize = 16;
pub const SECTION_ALIGN_BYTES: usize = 16;
