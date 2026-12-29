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
pub const VERSION: u32 = 2;
pub const HEADER_BYTES: usize = 32;

pub fn schema_header_ok(header: &[u8]) -> bool {
    header.len() >= 12 && header[..8] == MAGIC && u32::from_le_bytes([header[8], header[9], header[10], header[11]]) == VERSION
}
pub const SECTION_ENTRY_BYTES: usize = 16;
pub const SECTION_ALIGN_BYTES: usize = 16;
