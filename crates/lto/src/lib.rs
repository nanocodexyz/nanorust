mod codec;
mod dedup;
mod fast;
mod image;
mod pack;
mod reference;
mod thin;

pub use fast::{FastStats, Generated, LtoError, LtoInput, Prepared, generate, link_and_generate, prepare, write};
pub use image::{CHUNK_ITEMS, IMAGE_MAGIC, IMAGE_VERSION, Image, ShellFunc, decode_image, encode_image, summarize};
pub use pack::{PACK_MAGIC, PACK_VERSION, Pack, build_pack};
pub use reference::{ReferenceInput, reference_link_and_generate};
pub use thin::{ThinProfile, extract_summaries_auto};

use std::hash::{BuildHasher, Hasher};

#[derive(Default, Clone, Copy)]
pub struct FxBuild;

#[derive(Default)]
pub struct FxHasher {
    state: u64,
}

impl BuildHasher for FxBuild {
    type Hasher = FxHasher;

    #[inline(always)]
    fn build_hasher(&self) -> FxHasher {
        FxHasher::default()
    }
}

impl Hasher for FxHasher {
    #[inline(always)]
    fn finish(&self) -> u64 {
        self.state
    }

    #[inline(always)]
    fn write(&mut self, bytes: &[u8]) {
        const SEED: u64 = 0x517cc1b727220a95;
        let mut state = self.state;
        let (chunks, rest) = bytes.as_chunks::<8>();
        for chunk in chunks {
            let word = u64::from_ne_bytes(*chunk);
            state = (state.rotate_left(5) ^ word).wrapping_mul(SEED);
        }
        if !rest.is_empty() {
            let mut word = 0u64;
            for (index, &byte) in rest.iter().enumerate() {
                word |= u64::from(byte) << (index * 8);
            }
            state = (state.rotate_left(5) ^ word).wrapping_mul(SEED);
        }
        self.state = state;
    }

    #[inline(always)]
    fn write_u64(&mut self, value: u64) {
        self.state = (self.state.rotate_left(5) ^ value).wrapping_mul(0x517cc1b727220a95);
    }

    #[inline(always)]
    fn write_u32(&mut self, value: u32) {
        self.write_u64(u64::from(value));
    }

    #[inline(always)]
    fn write_usize(&mut self, value: usize) {
        self.write_u64(value as u64);
    }
}

pub(crate) struct DataTable<'a> {
    upstream: &'a [nanorust_ir::Data],
    overrides: Vec<Option<nanorust_ir::Data>>,
    extra: Vec<nanorust_ir::Data>,
    linkages: Vec<nanorust_ir::Linkage>,
}

impl<'a> DataTable<'a> {
    pub fn from_upstream(upstream: &'a [nanorust_ir::Data], extra_cap: usize) -> Self {
        let linkages = upstream.iter().map(|d| d.linkage).collect();
        let mut overrides = Vec::with_capacity(upstream.len());
        overrides.resize_with(upstream.len(), || None);
        Self {
            upstream,
            overrides,
            extra: Vec::with_capacity(extra_cap),
            linkages,
        }
    }

    pub fn from_slice(datas: &'a [nanorust_ir::Data]) -> Self {
        let linkages = datas.iter().map(|d| d.linkage).collect();
        Self {
            upstream: datas,
            overrides: Vec::new(),
            extra: Vec::new(),
            linkages,
        }
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.upstream.len() + self.extra.len()
    }

    #[inline(always)]
    pub fn linkage(&self, idx: usize) -> nanorust_ir::Linkage {
        self.linkages[idx]
    }

    #[inline(always)]
    pub fn set_linkage(&mut self, idx: usize, linkage: nanorust_ir::Linkage) {
        self.linkages[idx] = linkage;
    }

    #[inline(always)]
    pub fn get(&self, idx: usize) -> &nanorust_ir::Data {
        if idx < self.upstream.len() {
            if let Some(Some(ov)) = self.overrides.get(idx) {
                ov
            } else {
                &self.upstream[idx]
            }
        } else {
            &self.extra[idx - self.upstream.len()]
        }
    }

    #[inline(always)]
    pub fn get_opt(&self, idx: usize) -> Option<&nanorust_ir::Data> {
        if idx < self.len() { Some(self.get(idx)) } else { None }
    }

    pub fn set(&mut self, idx: usize, data: nanorust_ir::Data) {
        self.linkages[idx] = data.linkage;
        if idx < self.upstream.len() {
            self.overrides[idx] = Some(data);
        } else {
            self.extra[idx - self.upstream.len()] = data;
        }
    }

    pub fn get_mut(&mut self, idx: usize) -> &mut nanorust_ir::Data {
        if idx < self.upstream.len() {
            if self.overrides[idx].is_none() {
                let mut cloned = self.upstream[idx].clone();
                cloned.linkage = self.linkages[idx];
                self.overrides[idx] = Some(cloned);
            }
            self.overrides[idx].as_mut().expect("override populated")
        } else {
            &mut self.extra[idx - self.upstream.len()]
        }
    }

    pub fn push(&mut self, data: nanorust_ir::Data) {
        self.linkages.push(data.linkage);
        self.extra.push(data);
    }

    pub fn take_or_clone(&mut self, idx: usize) -> nanorust_ir::Data {
        let linkage = self.linkages[idx];
        let mut data = if idx < self.upstream.len() {
            if let Some(ov) = self.overrides[idx].take() {
                ov
            } else {
                self.upstream[idx].clone()
            }
        } else {
            std::mem::replace(
                &mut self.extra[idx - self.upstream.len()],
                nanorust_ir::Data {
                    name: String::new(),
                    linkage: nanorust_ir::Linkage::Local,
                    visibility: nanorust_ir::Visibility::Hidden,
                    align: 1,
                    mutable: false,
                    tls: false,
                    section: None,
                    init: None,
                },
            )
        };
        data.linkage = linkage;
        data
    }
}
