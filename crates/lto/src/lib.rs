mod codec;
mod fast;
mod image;
mod reference;

pub use fast::{FastStats, LtoError, LtoInput, link_and_generate};
pub use image::{IMAGE_MAGIC, IMAGE_VERSION, Image, ShellFunc, decode_image, encode_image, summarize};
pub use reference::{ReferenceInput, reference_link_and_generate};
