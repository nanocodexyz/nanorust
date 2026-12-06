mod codec;
mod fast;
mod image;
mod reference;

pub use fast::{FastStats, Generated, LtoError, LtoInput, Prepared, generate, link_and_generate, prepare, write};
pub use image::{IMAGE_MAGIC, IMAGE_VERSION, Image, ShellFunc, decode_image, encode_image, summarize};
pub use reference::{ReferenceInput, reference_link_and_generate};
